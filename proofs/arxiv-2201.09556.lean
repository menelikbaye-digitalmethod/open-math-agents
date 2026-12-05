import OMAStatements.S_arxiv_2201_09556

/-!
# Bounded prefix palindromic length implies ultimate periodicity

This file formalizes the proof that any infinite word over a finite alphabet
with bounded prefix palindromic length is ultimately periodic.
-/

namespace OMA.S_arxiv_2201_09556.Proof

open scoped Classical

/-! ## Core Definitions -/

/-- Factor of an infinite word `u` on `[i, j)`. -/
def wordSlice {α : Type} (u : ℕ → α) (i j : ℕ) : List α :=
  List.ofFn fun k : Fin (j - i) => u (i + k.val)

lemma wordSlice_zero {α : Type} (u : ℕ → α) (n : ℕ) :
    wordSlice u 0 n = List.ofFn fun i : Fin n => u i := by
  simp [wordSlice]

@[simp]
lemma wordSlice_length {α : Type} (u : ℕ → α) (i j : ℕ) :
    (wordSlice u i j).length = j - i := by
  simp [wordSlice]

lemma wordSlice_nil {α : Type} (u : ℕ → α) {i j : ℕ} (h : j ≤ i) :
    wordSlice u i j = [] := by
  rw [← List.length_eq_zero_iff, wordSlice_length]
  omega

lemma wordSlice_getElem {α : Type} (u : ℕ → α) (i j k : ℕ) (hk : k < (wordSlice u i j).length) :
    (wordSlice u i j)[k] = u (i + k) := by
  simp [wordSlice]

lemma wordSlice_append {α : Type} (u : ℕ → α) {i m j : ℕ} (h1 : i ≤ m) (h2 : m ≤ j) :
    wordSlice u i m ++ wordSlice u m j = wordSlice u i j := by
  apply List.ext_getElem
  · simp only [List.length_append, wordSlice_length]
    omega
  · intro k hk1 hk2
    simp only [List.length_append, wordSlice_length] at hk1 hk2
    by_cases hk : k < m - i
    · rw [List.getElem_append_left (by simpa using hk)]
      rw [wordSlice_getElem, wordSlice_getElem]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hk)]
      rw [wordSlice_getElem, wordSlice_getElem]
      congr 1
      simp only [wordSlice_length]
      omega

/-- Factor of a finite list `w` on `[i, j)`. -/
def listSlice {β : Type} (w : List β) (i j : ℕ) : List β :=
  (w.drop i).take (j - i)

lemma listSlice_length {β : Type} (w : List β) {i j : ℕ} (_h1 : i ≤ j) (h2 : j ≤ w.length) :
    (listSlice w i j).length = j - i := by
  simp [listSlice]
  omega

lemma listSlice_getElem {β : Type} (w : List β) {i j k : ℕ}
    (_hk : k < (listSlice w i j).length) (_hjk : i + k < w.length) :
    (listSlice w i j)[k] = w[i + k] := by
  simp [listSlice]

lemma listSlice_full {β : Type} (w : List β) :
    listSlice w 0 w.length = w := by
  simp [listSlice]

lemma listSlice_take {β : Type} (w : List β) (L : ℕ) :
    listSlice w 0 L = w.take L := by
  simp [listSlice]

lemma listSlice_append {β : Type} (w : List β) {i m j : ℕ} (h1 : i ≤ m) (h2 : m ≤ j) :
    listSlice w i m ++ listSlice w m j = listSlice w i j := by
  simp only [listSlice]
  have hdrop : w.drop m = (w.drop i).drop (m - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have htake : j - i = (m - i) + (j - m) := by omega
  rw [htake, List.take_add]

lemma listSlice_listSlice {β : Type} (w : List β) {a b i j : ℕ}
    (h1 : i ≤ j) (h2 : a + j ≤ b) :
    listSlice (listSlice w a b) i j = listSlice w (a + i) (a + j) := by
  simp only [listSlice]
  rw [List.drop_take, List.take_take]
  have hdrop : (w.drop a).drop i = w.drop (a + i) := by
    rw [List.drop_drop]
  rw [hdrop]
  congr 1
  omega

lemma listSlice_wordSlice {α : Type} (u : ℕ → α) {a b i j : ℕ}
    (h1 : i ≤ j) (h2 : a + j ≤ b) :
    listSlice (wordSlice u a b) i j = wordSlice u (a + i) (a + j) := by
  apply List.ext_getElem
  · rw [listSlice_length]
    · simp [wordSlice_length]
      omega
    · exact h1
    · simp [wordSlice_length]
      omega
  · intro k hk1 hk2
    rw [listSlice_length _ h1 (by simp [wordSlice_length]; omega)] at hk1
    rw [listSlice_getElem]
    · rw [wordSlice_getElem, wordSlice_getElem]
      · ring_nf
    · simp [wordSlice_length]
      omega

/-- A list is a palindrome when it equals its reverse. -/
def IsPal {β : Type} (w : List β) : Prop :=
  w.reverse = w

/-- A positive integer `p` is a period of `w`. -/
def HasPeriod {β : Type} (w : List β) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i (h : i + p < w.length), w[i] = w[i + p]

/-- A nonempty palindrome of order `< 3`, meaning every period `p` satisfies `w.length < 3 * p`. -/
def IsLowOrderPal {β : Type} (w : List β) : Prop :=
  w ≠ [] ∧ w.reverse = w ∧ ∀ p, HasPeriod w p → w.length < 3 * p

/-- Lengths of nonempty prefixes of `w` that are low-order palindromes. -/
noncomputable def lowOrderLengths {β : Type} (w : List β) : Finset ℕ :=
  (Finset.Icc 1 w.length).filter (fun L => IsLowOrderPal (w.take L))

/-- Number of low-order palindromic prefixes of `w`. -/
noncomputable def lowOrderCount {β : Type} (w : List β) : ℕ :=
  (lowOrderLengths w).card

/-! ## Pillar 1: Saarela's Prefix-to-Factor Palindromic Length Bound -/

lemma hasPalFactorization_nil {α : Type} (C : ℕ) :
    HasPalFactorization C ([] : List α) :=
  ⟨[], by simp, by simp, rfl⟩

lemma hasPalFactorization_singleton {α : Type} {w : List α} (hne : w ≠ []) (hpal : IsPal w) :
    HasPalFactorization 1 w :=
  ⟨[w], by simp, by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨hne, hpal⟩,
    by simp⟩

lemma hasPalFactorization_mono {α : Type} {C₁ C₂ : ℕ} {w : List α} (h : C₁ ≤ C₂)
    (hw : HasPalFactorization C₁ w) : HasPalFactorization C₂ w := by
  rcases hw with ⟨L, hlen, hpal, hflat⟩
  exact ⟨L, hlen.trans h, hpal, hflat⟩

lemma hasPalFactorization_append {α : Type} {a b : ℕ} {x y : List α}
    (hx : HasPalFactorization a x) (hy : HasPalFactorization b y) :
    HasPalFactorization (a + b) (x ++ y) := by
  rcases hx with ⟨Lx, hlx, hpx, hfx⟩
  rcases hy with ⟨Ly, hly, hpy, hfy⟩
  refine ⟨Lx ++ Ly, ?_, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hpx z hz
    · exact hpy z hz
  · simp [hfx, hfy]

lemma hasPalFactorization_reverse {α : Type} {C : ℕ} {w : List α}
    (hw : HasPalFactorization C w) : HasPalFactorization C w.reverse := by
  rcases hw with ⟨L, hlen, hpal, hflat⟩
  refine ⟨L.reverse, ?_, ?_, ?_⟩
  · simpa using hlen
  · intro x hx
    exact hpal x (List.mem_reverse.mp hx)
  · rw [← hflat]
    clear hlen hflat w
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatten_cons, List.reverse_append, List.reverse_cons, List.flatten_append]
      rw [ih (fun x hx => hpal x (List.mem_cons_of_mem _ hx))]
      have hpa : a.reverse = a := (hpal a (List.mem_cons_self ..)).2
      simp [hpa]

lemma pal_suffix_of_pal {α : Type} :
    ∀ n (p r : List α), (p ++ r).length ≤ n → IsPal p → IsPal (p ++ r) →
      HasPalFactorization 2 r := by
  intro n
  induction n with
  | zero =>
    intro p r hlen _ _
    have hr : r = [] := by
      rw [← List.length_eq_zero_iff]
      rw [List.length_append] at hlen
      omega
    subst hr
    exact hasPalFactorization_nil 2
  | succ n ih =>
    intro p r hlen hp hpr
    by_cases hp0 : p = []
    · subst hp0
      simp only [List.nil_append] at hpr
      by_cases hr0 : r = []
      · subst hr0; exact hasPalFactorization_nil 2
      · exact hasPalFactorization_mono (by omega) (hasPalFactorization_singleton hr0 hpr)
    by_cases hr0 : r = []
    · subst hr0; exact hasPalFactorization_nil 2
    have hrev : r.reverse ++ p = p ++ r := by
      have h1 : (p ++ r).reverse = r.reverse ++ p.reverse := List.reverse_append
      rw [hpr, hp] at h1
      exact h1.symm
    by_cases hle : p.length ≤ r.length
    · let m := r.take (r.length - p.length)
      have hr_eq : r = m ++ p := by
        have h1 : r = r.take (r.length - p.length) ++ r.drop (r.length - p.length) :=
          (List.take_append_drop _ _).symm
        have h2 := congr_arg (List.drop r.length) hrev
        have hl : (r.reverse ++ p).drop r.length = p := by
          rw [List.drop_append]
          simp [List.length_reverse]
        have hr_d : (p ++ r).drop r.length = r.drop (r.length - p.length) := by
          rw [List.drop_append]
          have hnil : p.drop r.length = [] := List.drop_eq_nil_of_le hle
          simp [hnil]
        rw [hl, hr_d] at h2
        rw [h1, ← h2]
      have hm_pal : IsPal m := by
        have h1 : (p ++ r).reverse = p ++ r := hpr
        rw [hr_eq] at h1
        have hpmp : p ++ (m ++ p) = p ++ (m.reverse ++ p) := by
          have h2 : (p ++ (m ++ p)).reverse = p ++ (m.reverse ++ p) := by
            simp only [List.reverse_append, List.append_assoc]
            rw [hp]
          rw [← h2, h1]
        have h3 := List.append_cancel_left hpmp
        exact (List.append_cancel_right h3).symm
      rw [hr_eq]
      by_cases hm0 : m = []
      · rw [hm0, List.nil_append]
        exact hasPalFactorization_mono (by omega) (hasPalFactorization_singleton hp0 hp)
      · exact hasPalFactorization_append
          (hasPalFactorization_singleton hm0 hm_pal)
          (hasPalFactorization_singleton hp0 hp)
    · have hlt : r.length < p.length := Nat.lt_of_not_le hle
      let p' := p.drop r.length
      have hp_eq : p = r.reverse ++ p' := by
        have h2 := congr_arg (List.take r.length) hrev
        have hl : (r.reverse ++ p).take r.length = r.reverse := by
          rw [List.take_left' (by simp)]
        have hr_t : (p ++ r).take r.length = p.take r.length := by
          rw [List.take_append_of_le_length hlt.le]
        rw [hl, hr_t] at h2
        calc p = p.take r.length ++ p.drop r.length := (List.take_append_drop _ _).symm
          _ = r.reverse ++ p' := by rw [← h2]
      have hp'_pal : IsPal p' := by
        have h1 : (p ++ r).reverse = p ++ r := hpr
        rw [hp_eq] at h1
        simp only [List.append_assoc, List.reverse_append, List.reverse_reverse] at h1
        have h2 : r.reverse ++ (p'.reverse ++ r) = r.reverse ++ (p' ++ r) := by
          simpa [List.append_assoc] using h1
        have h3 := List.append_cancel_left h2
        exact List.append_cancel_right h3
      have hp_eq2 : p = p' ++ r := by
        have h1 : p.reverse = p := hp
        rw [hp_eq] at h1
        simp only [List.reverse_append, List.reverse_reverse] at h1
        rw [hp'_pal] at h1
        rw [← hp_eq] at h1
        exact h1.symm
      have hlen_sub : (p' ++ r).length ≤ n := by
        rw [← hp_eq2]
        simp only [List.length_append] at hlen
        have hrpos : 0 < r.length := List.length_pos_of_ne_nil hr0
        omega
      exact ih p' r hlen_sub hp'_pal (hp_eq2 ▸ hp)

lemma saarela_triangle {α : Type} :
    ∀ n (a b : ℕ) (x y : List α), (x ++ y).length ≤ n →
      HasPalFactorization a x → HasPalFactorization b (x ++ y) →
      HasPalFactorization (a + b) y := by
  intro n
  induction n with
  | zero =>
    intro a b x y hlen _ _
    have hy : y = [] := by
      rw [← List.length_eq_zero_iff]
      rw [List.length_append] at hlen
      omega
    subst hy
    exact hasPalFactorization_nil _
  | succ n ih =>
    intro a b x y hlen hx hxy
    by_cases hx0 : x = []
    · subst hx0
      simp only [List.nil_append] at hxy
      exact hasPalFactorization_mono (by omega) hxy
    by_cases hy0 : y = []
    · subst hy0
      exact hasPalFactorization_nil _
    have hxy0 : x ++ y ≠ [] := by simp [hx0]
    rcases hx with ⟨Lx, hlx, hpx, hfx⟩
    rcases hxy with ⟨Lxy, hlxy, hpxy, hfxy⟩
    cases Lx with
    | nil => simp at hfx; contradiction
    | cons p₁ Lx' =>
      cases Lxy with
      | nil => simp at hfxy; exact absurd hfxy.1 hx0
      | cons q₁ Lxy' =>
        have hp₁ : p₁ ≠ [] ∧ IsPal p₁ := hpx p₁ (List.mem_cons_self ..)
        have hq₁ : q₁ ≠ [] ∧ IsPal q₁ := hpxy q₁ (List.mem_cons_self ..)
        have hx'_fac : HasPalFactorization (a - 1) Lx'.flatten :=
          ⟨Lx', by simp at hlx; omega, fun z hz => hpx z (List.mem_cons_of_mem _ hz), rfl⟩
        have hz'_fac : HasPalFactorization (b - 1) Lxy'.flatten :=
          ⟨Lxy', by simp at hlxy; omega, fun z hz => hpxy z (List.mem_cons_of_mem _ hz), rfl⟩
        have ha1 : 1 ≤ a := by simp at hlx; omega
        have hb1 : 1 ≤ b := by simp at hlxy; omega
        have heq_cat : p₁ ++ (Lx'.flatten ++ y) = q₁ ++ Lxy'.flatten := by
          have hx_eq : p₁ ++ Lx'.flatten = x := by simpa using hfx
          have hxy_eq : q₁ ++ Lxy'.flatten = x ++ y := by simpa using hfxy
          rw [← List.append_assoc, hx_eq, hxy_eq]
        rcases lt_trichotomy p₁.length q₁.length with hlt | heq | hgt
        · let r := q₁.drop p₁.length
          have hq₁_eq : q₁ = p₁ ++ r := by
            have htake := congr_arg (List.take p₁.length) heq_cat
            rw [List.take_left, List.take_append_of_le_length hlt.le] at htake
            calc q₁ = q₁.take p₁.length ++ q₁.drop p₁.length := (List.take_append_drop _ _).symm
              _ = p₁ ++ r := by rw [← htake]
          have hr_fac : HasPalFactorization 2 r :=
            pal_suffix_of_pal (q₁.length) p₁ r (by rw [← hq₁_eq]) hp₁.2 (hq₁_eq ▸ hq₁.2)
          have hsub : Lx'.flatten ++ y = r ++ Lxy'.flatten := by
            rw [hq₁_eq, List.append_assoc] at heq_cat
            exact List.append_cancel_left heq_cat
          have hlen_sub : (Lx'.flatten ++ y).length ≤ n := by
            have hx_eq : p₁ ++ Lx'.flatten = x := by simpa using hfx
            have hp_pos : 0 < p₁.length := List.length_pos_of_ne_nil hp₁.1
            have h1 : (x ++ y).length = p₁.length + (Lx'.flatten ++ y).length := by
              rw [← hx_eq, List.append_assoc, List.length_append]
            omega
          have hres := ih (a - 1) (2 + (b - 1)) Lx'.flatten y hlen_sub hx'_fac
            (hsub ▸ hasPalFactorization_append hr_fac hz'_fac)
          exact hasPalFactorization_mono (by omega) hres
        · have hpq : p₁ = q₁ := by
            have htake := congr_arg (List.take p₁.length) heq_cat
            rw [List.take_left, heq, List.take_left] at htake
            exact htake
          subst hpq
          have hsub : Lx'.flatten ++ y = Lxy'.flatten := List.append_cancel_left heq_cat
          have hlen_sub : (Lx'.flatten ++ y).length ≤ n := by
            have hx_eq : p₁ ++ Lx'.flatten = x := by simpa using hfx
            have hp_pos : 0 < p₁.length := List.length_pos_of_ne_nil hp₁.1
            have h1 : (x ++ y).length = p₁.length + (Lx'.flatten ++ y).length := by
              rw [← hx_eq, List.append_assoc, List.length_append]
            omega
          have hres := ih (a - 1) (b - 1) Lx'.flatten y hlen_sub hx'_fac (hsub ▸ hz'_fac)
          exact hasPalFactorization_mono (by omega) hres
        · let s := p₁.drop q₁.length
          have hp₁_eq : p₁ = q₁ ++ s := by
            have htake := congr_arg (List.take q₁.length) heq_cat
            rw [List.take_append_of_le_length hgt.le, List.take_left] at htake
            calc p₁ = p₁.take q₁.length ++ p₁.drop q₁.length := (List.take_append_drop _ _).symm
              _ = q₁ ++ s := by rw [htake]
          have hs_fac : HasPalFactorization 2 s :=
            pal_suffix_of_pal (p₁.length) q₁ s (by rw [← hp₁_eq]) hq₁.2 (hp₁_eq ▸ hp₁.2)
          have hsub : (s ++ Lx'.flatten) ++ y = Lxy'.flatten := by
            have heq2 : q₁ ++ (s ++ (Lx'.flatten ++ y)) = q₁ ++ Lxy'.flatten := by
              rw [← List.append_assoc, ← hp₁_eq]
              exact heq_cat
            simpa [List.append_assoc] using List.append_cancel_left heq2
          have hlen_sub : ((s ++ Lx'.flatten) ++ y).length ≤ n := by
            have hxy_eq : q₁ ++ Lxy'.flatten = x ++ y := by simpa using hfxy
            have hq_pos : 0 < q₁.length := List.length_pos_of_ne_nil hq₁.1
            have hlen2 : (q₁ ++ Lxy'.flatten).length ≤ n + 1 := hxy_eq ▸ hlen
            rw [List.length_append] at hlen2
            rw [hsub]
            omega
          have hres := ih (2 + (a - 1)) (b - 1) (s ++ Lx'.flatten) y hlen_sub
            (hasPalFactorization_append hs_fac hx'_fac) (hsub ▸ hz'_fac)
          exact hasPalFactorization_mono (by omega) hres

lemma bounded_factor_of_bounded_prefix {α : Type} {u : ℕ → α}
    (h : BoundedPrefixPalLength u) :
    ∃ K, ∀ i j, HasPalFactorization K (wordSlice u i j) := by
  rcases h with ⟨C, hC⟩
  refine ⟨2 * C, fun i j => ?_⟩
  by_cases hij : j ≤ i
  · rw [wordSlice_nil u hij]
    exact hasPalFactorization_nil _
  · have hle : i ≤ j := Nat.le_of_not_le hij
    have hcat : wordSlice u 0 i ++ wordSlice u i j = wordSlice u 0 j :=
      wordSlice_append u (Nat.zero_le i) hle
    have hi : HasPalFactorization C (wordSlice u 0 i) := by
      rw [wordSlice_zero]; exact hC i
    have hj : HasPalFactorization C (wordSlice u 0 j) := by
      rw [wordSlice_zero]; exact hC j
    have htri := saarela_triangle (wordSlice u 0 j).length C C (wordSlice u 0 i) (wordSlice u i j)
      (by rw [hcat]) hi (hcat ▸ hj)
    exact hasPalFactorization_mono (by omega) htri

/-! ## Pillar 2: Periods, Fine-Wilf Theorem, and Low-Order Palindrome Growth -/

lemma list_getElem_congr {β : Type} {w : List β} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (h : i = j) :
    w[i]'hi = w[j]'hj := by
  subst h; rfl

lemma pal_getElem {β : Type} {w : List β} (hw : IsPal w) {j : ℕ} (hj : j < w.length) :
    w[j]'hj = w[w.length - 1 - j]'(by omega) := by
  have hrev : w.reverse[j]'(by simpa using hj) = w[w.length - 1 - j]'(by omega) :=
    List.getElem_reverse (by simpa using hj)
  have h1 : some (w.reverse[j]'(by simpa using hj)) = some (w[j]'hj) := by
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hw]
  exact (Option.some.inj h1).symm.trans hrev

lemma hasPeriod_take {β : Type} {w : List β} {p L : ℕ} (hp : HasPeriod w p) :
    HasPeriod (w.take L) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  simp only [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hp.2 i (by omega)

lemma hasPeriod_drop {β : Type} {w : List β} {p k : ℕ} (hp : HasPeriod w p) :
    HasPeriod (w.drop k) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  exact (hp.2 (k + i) (by omega)).trans (list_getElem_congr (by omega) (by omega) (by omega))

lemma hasPeriod_listSlice {β : Type} {w : List β} {p i j : ℕ} (hp : HasPeriod w p) :
    HasPeriod (listSlice w i j) p :=
  hasPeriod_take (hasPeriod_drop hp)

lemma hasPeriod_multiple {β : Type} {w : List β} {p : ℕ} (hp : HasPeriod w p) :
    ∀ k : ℕ, 0 < k → HasPeriod w (k * p) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hp
    · refine ⟨Nat.mul_pos (Nat.succ_pos _) hp.1, fun i hi => ?_⟩
      have ihk := ih hkpos
      have hk1 : i + k * p < w.length := by
        have : k * p ≤ (k + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ k)
        omega
      have hk2 : i + k * p + p < w.length := by
        rw [Nat.succ_mul] at hi
        omega
      have h1 := ihk.2 i hk1
      have h2 := hp.2 (i + k * p) hk2
      exact h1.trans (h2.trans (list_getElem_congr (by omega) hi (by ring)))

lemma hasPeriod_eq_of_mod {β : Type} {w : List β} {p : ℕ} (hp : HasPeriod w p)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hmod : i % p = j % p) :
    w[i] = w[j] := by
  have hp0 : 0 < p := hp.1
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hmod.symm (Nat.le_of_not_le hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  have hdiv : p ∣ (j - i) := by
    have hi_eq := Nat.div_add_mod i p
    have hj_eq := Nat.div_add_mod j p
    refine ⟨j / p - i / p, ?_⟩
    zify [hij, Nat.div_le_div_right hij]
    have h1 : (p : ℤ) * (i / p) + (i % p : ℤ) = i := by exact_mod_cast hi_eq
    have h2 : (p : ℤ) * (j / p) + (j % p : ℤ) = j := by exact_mod_cast hj_eq
    have h3 : (i % p : ℤ) = j % p := by exact_mod_cast hmod
    linarith
  rcases hdiv with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hikp : i + k * p = j := by
    have h1 : k * p = p * k := Nat.mul_comm k p
    omega
  have hmult := (hasPeriod_multiple hp k hkpos).2 i (by omega)
  exact hmult.trans (list_getElem_congr (by omega) hj hikp)

lemma fine_wilf_aux {β : Type} :
    ∀ n (w : List β) (p q : ℕ), p + q ≤ n →
      HasPeriod w p → HasPeriod w q → p + q - Nat.gcd p q ≤ w.length →
      HasPeriod w (Nat.gcd p q) := by
  intro n
  induction n with
  | zero =>
    intro w p q hsum hp _ _
    have : p = 0 := by omega
    exact absurd hp.1 (by omega)
  | succ n ih =>
    intro w p q hsum hp hq hlen
    wlog hpq : p ≤ q generalizing w p q
    · rw [Nat.gcd_comm]
      exact this w q p (by omega) hq hp (by rw [Nat.gcd_comm]; omega) (Nat.le_of_not_le hpq)
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · simpa using hp
    by_cases hdvd : p ∣ q
    · rw [Nat.gcd_eq_left hdvd]
      exact hp
    have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.1
    have hg_dvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
    have hg_dvd_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
    have hg_lt_p : Nat.gcd p q < p := by
      rcases lt_or_eq_of_le (Nat.le_of_dvd hp.1 hg_dvd_p) with h | h
      · exact h
      · exfalso; apply hdvd; rw [← h]; exact hg_dvd_q
    have hq_ge : p + Nat.gcd p q ≤ q := by
      rcases hg_dvd_p with ⟨a, ha⟩
      rcases hg_dvd_q with ⟨b, hb⟩
      have hab : a < b := by nlinarith
      nlinarith
    have h2p : 2 * p ≤ w.length := by omega
    have hqp_pos : 0 < q - p := by omega
    let w' := w.drop p
    have hw'_p : HasPeriod w' p := hasPeriod_drop hp
    have hw'_qp : HasPeriod w' (q - p) := by
      refine ⟨hqp_pos, fun i hi => ?_⟩
      simp only [w', List.length_drop] at hi
      simp only [w', List.getElem_drop]
      have h1 : w[p + i]'(by omega) = w[i]'(by omega) :=
        (list_getElem_congr (by omega) (by omega) (by omega)).trans (hp.2 i (by omega)).symm
      have h2 : w[i]'(by omega) = w[i + q]'(by omega) := hq.2 i (by omega)
      have h3 : w[i + q]'(by omega) = w[p + (i + (q - p))]'(by omega) :=
        list_getElem_congr (by omega) (by omega) (by omega)
      exact h1.trans (h2.trans h3)
    have hgcd_eq : Nat.gcd p (q - p) = Nat.gcd p q := by
      rw [Nat.gcd_comm, Nat.gcd_sub_self_left hpq, Nat.gcd_comm]
    have hw'_len : p + (q - p) - Nat.gcd p (q - p) ≤ w'.length := by
      rw [hgcd_eq]
      simp only [w', List.length_drop]
      omega
    have hw'_g : HasPeriod w' (Nat.gcd p q) := by
      rw [← hgcd_eq]
      exact ih w' p (q - p) (by omega) hw'_p hw'_qp hw'_len
    refine ⟨hg_pos, fun i hi => ?_⟩
    by_cases hip : p ≤ i
    · have hget := hw'_g.2 (i - p) (by simp only [w', List.length_drop]; omega)
      simp only [w', List.getElem_drop] at hget
      exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
        (hget.trans (list_getElem_congr (by omega) (by omega) (by omega)))
    · have hip_lt : i < p := Nat.lt_of_not_le hip
      have hw_ip : w[i]'(by omega) = w[i + p]'(by omega) := hp.2 i (by omega)
      by_cases higp : i + Nat.gcd p q < p
      · have hw_igp : w[i + Nat.gcd p q]'(by omega) = w[i + Nat.gcd p q + p]'(by omega) :=
          hp.2 (i + Nat.gcd p q) (by omega)
        have hget := hw'_g.2 i (by simp only [w', List.length_drop]; omega)
        simp only [w', List.getElem_drop] at hget
        have ha : w[i + p]'(by omega) = w[p + i]'(by omega) :=
          list_getElem_congr (by omega) (by omega) (by omega)
        have hb : w[p + (i + Nat.gcd p q)]'(by omega) = w[i + Nat.gcd p q + p]'(by omega) :=
          list_getElem_congr (by omega) (by omega) (by omega)
        exact hw_ip.trans (ha.trans (hget.trans (hb.trans hw_igp.symm)))
      · have higp_ge : p ≤ i + Nat.gcd p q := Nat.le_of_not_lt higp
        have hmod : (i + Nat.gcd p q - p) % Nat.gcd p q = i % Nat.gcd p q := by
          rcases hg_dvd_p with ⟨c, hc⟩
          have hc1 : 1 ≤ c := by
            by_contra hc0
            have : c = 0 := by omega
            subst this; simp at hc; omega
          have hstep : i = (i + Nat.gcd p q - p) + (c - 1) * Nat.gcd p q := by
            zify [higp_ge, hc1]
            have hcz : (c : ℤ) * (Nat.gcd p q : ℤ) = (p : ℤ) := by
              exact_mod_cast (Nat.mul_comm c (Nat.gcd p q)).trans hc.symm
            nlinarith
          conv_rhs => rw [hstep, Nat.add_mul_mod_self_right]
        have hget := hasPeriod_eq_of_mod hw'_g
          (by simp only [w', List.length_drop]; omega)
          (by simp only [w', List.length_drop]; omega)
          hmod
        simp only [w', List.getElem_drop] at hget
        have ha : w[p + (i + Nat.gcd p q - p)]'(by omega) = w[i + Nat.gcd p q]'(by omega) :=
          list_getElem_congr (by omega) (by omega) (by omega)
        have hb : w[i + p]'(by omega) = w[p + i]'(by omega) :=
          list_getElem_congr (by omega) (by omega) (by omega)
        exact hw_ip.trans (hb.trans (hget.symm.trans ha))

lemma fine_wilf {β : Type} {w : List β} {p q : ℕ}
    (hp : HasPeriod w p) (hq : HasPeriod w q) (hlen : p + q - Nat.gcd p q ≤ w.length) :
    HasPeriod w (Nat.gcd p q) :=
  fine_wilf_aux (p + q) w p q le_rfl hp hq hlen

lemma period_of_pal_prefix {β : Type} {t u : List β}
    (ht : IsPal t) (hu_pref : u <+: t) (hu : IsPal u) (hlt : u.length < t.length) :
    HasPeriod t (t.length - u.length) := by
  refine ⟨by omega, fun i hi => ?_⟩
  let d := t.length - u.length
  rcases hu_pref with ⟨r, rfl⟩
  have hget_u : ∀ j (hj : j < u.length), (u ++ r)[j]'(by simp; omega) = u[j] := fun j hj =>
    List.getElem_append_left hj
  have hi_u : i < u.length := by simp only [List.length_append] at hi; exact Nat.lt_of_add_lt_add_right (by omega : i + d < u.length + d)
  have hrev_idx : (u ++ r).length - 1 - (u.length - 1 - i) = i + d := by simp [d]; omega
  calc (u ++ r)[i] = u[i] := hget_u i hi_u
    _ = u[u.length - 1 - i] := pal_getElem hu hi_u
    _ = (u ++ r)[u.length - 1 - i] := (hget_u _ (by omega)).symm
    _ = (u ++ r)[(u ++ r).length - 1 - (u.length - 1 - i)] := pal_getElem ht (by simp; omega)
    _ = (u ++ r)[i + d] := list_getElem_congr (by simp; omega) hi hrev_idx

lemma pal_prefix_of_period {β : Type} {t : List β} {d : ℕ}
    (ht : IsPal t) (hp : HasPeriod t d) (hd : d < t.length) :
    IsPal (t.take (t.length - d)) := by
  have hlen : (t.take (t.length - d)).length = t.length - d := by
    rw [List.length_take]; omega
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_reverse, hlen] at hi1
    rw [hlen] at hi2
    rw [List.getElem_reverse, List.getElem_take, List.getElem_take]
    simp only [hlen]
    have hlt1 : t.length - d - 1 - i + d < t.length := by omega
    have hlt2 : t.length - 1 - i < t.length := by omega
    have hlt3 : i < t.length := by omega
    have h1 := hp.2 (t.length - d - 1 - i) hlt1
    have h2 := @list_getElem_congr β t (t.length - d - 1 - i + d) (t.length - 1 - i) hlt1 hlt2 (by omega)
    have h3 := (pal_getElem ht hlt3).symm
    exact h1.trans (h2.trans h3)

lemma pal_suffix_eq_prefix {β : Type} {t u : List β}
    (ht : IsPal t) (hu_pref : u <+: t) (hu : IsPal u) :
    listSlice t (t.length - u.length) t.length = u := by
  rcases hu_pref with ⟨r, rfl⟩
  have hlen : (u ++ r).length = u.length + r.length := List.length_append
  have hget_u : ∀ j (hj : j < u.length), (u ++ r)[j]'(by omega) = u[j] := fun j hj =>
    List.getElem_append_left hj
  apply List.ext_getElem
  · rw [listSlice_length _ (by omega) le_rfl]
    omega
  · intro j hj1 hj2
    rw [listSlice_length _ (by omega) le_rfl] at hj1
    have hj_len : j < (listSlice (u ++ r) ((u ++ r).length - u.length) (u ++ r).length).length := by
      rw [listSlice_length _ (by omega) le_rfl]; exact hj1
    have hlt1 : (u ++ r).length - u.length + j < (u ++ r).length := by omega
    have hlt2 : (u ++ r).length - 1 - ((u ++ r).length - u.length + j) < (u ++ r).length := by omega
    have hlt3 : u.length - 1 - j < u.length := by omega
    have hlt4 : u.length - 1 - j < (u ++ r).length := by omega
    rw [listSlice_getElem _ hj_len hlt1]
    have hidx : (u ++ r).length - 1 - ((u ++ r).length - u.length + j) = u.length - 1 - j := by
      omega
    have h1 := pal_getElem ht hlt1
    have h2 := @list_getElem_congr β (u ++ r) _ (u.length - 1 - j) hlt2 hlt4 hidx
    have h3 := hget_u (u.length - 1 - j) hlt3
    have h4 := (pal_getElem hu hj2).symm
    exact h1.trans (h2.trans (h3.trans h4))

lemma lowOrder_growth {β : Type} {p₁ p₂ : List β}
    (_h₁ : IsLowOrderPal p₁) (h₂ : IsLowOrderPal p₂)
    (hpref : p₁ <+: p₂) (hlt : p₁.length < p₂.length) :
    3 * p₁.length < 2 * p₂.length := by
  have hper := period_of_pal_prefix h₂.2.1 hpref _h₁.2.1 hlt
  have hord := h₂.2.2 (p₂.length - p₁.length) hper
  omega

lemma lowOrder_double_step {β : Type} {p₁ p₂ p₃ : List β}
    (h₁ : IsLowOrderPal p₁) (h₂ : IsLowOrderPal p₂) (h₃ : IsLowOrderPal p₃)
    (h₁₂ : p₁ <+: p₂) (h₂₃ : p₂ <+: p₃)
    (hlt₁ : p₁.length < p₂.length) (hlt₂ : p₂.length < p₃.length) :
    2 * p₁.length < p₃.length := by
  have hg1 := lowOrder_growth h₁ h₂ h₁₂ hlt₁
  have hg2 := lowOrder_growth h₂ h₃ h₂₃ hlt₂
  have hp1_pos : 0 < p₁.length := List.length_pos_of_ne_nil h₁.1
  omega

lemma exists_period_self {β : Type} {w : List β} (hw : w ≠ []) :
    ∃ d, HasPeriod w d := by
  refine ⟨w.length, List.length_pos_of_ne_nil hw, fun i hi => ?_⟩
  omega

/-! ## Pillar 3: Infinitely Many Low-Order Prefixes, Padding, and Ordinary Factor -/

lemma isLowOrderPal_singleton {β : Type} (x : β) : IsLowOrderPal [x] := by
  refine ⟨by simp, by simp, fun p hp => ?_⟩
  have hp1 : 0 < p := hp.1
  simp only [List.length_singleton]
  omega

lemma one_mem_lowOrderLengths {β : Type} {w : List β} (hw : w ≠ []) :
    1 ∈ lowOrderLengths w := by
  simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, List.length_pos_of_ne_nil hw⟩, ?_⟩
  cases w with
  | nil => contradiction
  | cons x xs => simpa using isLowOrderPal_singleton x

lemma one_le_lowOrderCount {β : Type} {w : List β} (hw : w ≠ []) :
    1 ≤ lowOrderCount w :=
  Finset.card_pos.mpr ⟨1, one_mem_lowOrderLengths hw⟩

lemma fpz_inf_pal_prefixes_aux {α : Type} :
    ∀ C : ℕ, ∀ (u : ℕ → α) (S : Set ℕ), S.Infinite →
      (∀ n ∈ S, HasPalFactorization C (wordSlice u 0 n)) →
      ∃ k, { L : ℕ | 0 < L ∧ IsPal (wordSlice u k (k + L)) }.Infinite := by
  intro C
  induction C with
  | zero =>
    intro u S hS hfac
    exfalso
    rcases (hS.sdiff (Set.finite_singleton 0)).nonempty with ⟨n, hnS, hn0⟩
    have hn0' : n ≠ 0 := hn0
    rcases hfac n hnS with ⟨L, hL0, _, hflat⟩
    have hLn : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL0)
    subst hLn
    have : (wordSlice u 0 n).length = 0 := by rw [← hflat]; simp
    rw [wordSlice_length] at this
    omega
  | succ C ih =>
    intro u S hS hfac
    let S' := S \ {0}
    have hS' : S'.Infinite := hS.sdiff (Set.finite_singleton 0)
    have hchoice : ∀ n ∈ S', ∃ L : ℕ, 0 < L ∧ L ≤ n ∧
        IsPal (wordSlice u 0 L) ∧ HasPalFactorization C (wordSlice u L n) := by
      intro n hn
      have hnS : n ∈ S := hn.1
      have hn0 : n ≠ 0 := hn.2
      rcases hfac n hnS with ⟨Ls, hlen, hpal, hflat⟩
      cases Ls with
      | nil =>
        have : (wordSlice u 0 n).length = 0 := by rw [← hflat]; simp
        rw [wordSlice_length] at this
        omega
      | cons p t =>
        have hp := hpal p (List.mem_cons_self ..)
        have hlen_p : 0 < p.length := List.length_pos_of_ne_nil hp.1
        have hpn : p.length ≤ n := by
          have h1 := congr_arg List.length hflat
          simp only [List.flatten_cons, List.length_append, wordSlice_length, Nat.sub_zero] at h1
          omega
        have hcat : wordSlice u 0 p.length ++ wordSlice u p.length n = wordSlice u 0 n :=
          wordSlice_append u (Nat.zero_le _) hpn
        have hp_eq : p = wordSlice u 0 p.length := by
          have h1 : (p :: t).flatten = p ++ t.flatten := rfl
          rw [h1, ← hcat] at hflat
          have htake := congr_arg (List.take p.length) hflat
          rwa [List.take_left, List.take_left' (by simp [wordSlice_length])] at htake
        have ht_eq : t.flatten = wordSlice u p.length n := by
          have h1 : (p :: t).flatten = p ++ t.flatten := rfl
          rw [h1, ← hcat, ← hp_eq] at hflat
          exact List.append_cancel_left hflat
        refine ⟨p.length, hlen_p, hpn, hp_eq ▸ hp.2, ⟨t, by simp at hlen; omega, ?_, ht_eq⟩⟩
        intro x hx
        exact hpal x (List.mem_cons_of_mem _ hx)
    choose f hf using hchoice
    let f' : ℕ → ℕ := fun n => if h : n ∈ S' then f n h else 0
    have hf' : ∀ n (hn : n ∈ S'), f' n = f n hn := fun n hn => dif_pos hn
    by_cases himg : (f' '' S').Infinite
    · refine ⟨0, himg.mono ?_⟩
      rintro L ⟨n, hn, rfl⟩
      rw [hf' n hn]
      have hfn := hf n hn
      simpa using ⟨hfn.1, hfn.2.2.1⟩
    · have hfin : (f' '' S').Finite := Set.not_infinite.mp himg
      have hsub : S' ⊆ ⋃ L ∈ (f' '' S'), { n ∈ S' | f' n = L } := by
        intro n hn
        exact Set.mem_biUnion ⟨n, hn, rfl⟩ ⟨hn, rfl⟩
      have hex : ∃ L ∈ (f' '' S'), { n ∈ S' | f' n = L }.Infinite := by
        by_contra hall
        push Not at hall
        exact hS' ((hfin.biUnion hall).subset hsub)
      rcases hex with ⟨L, ⟨n₀, hn₀, rfl⟩, hfib⟩
      set L₀ := f' n₀
      have hL₀_pos : 0 < L₀ := by
        dsimp only [L₀]
        rw [hf' n₀ hn₀]
        exact (hf n₀ hn₀).1
      let u' : ℕ → α := fun i => u (L₀ + i)
      let T : Set ℕ := (fun n => n - L₀) '' { n ∈ S' | f' n = L₀ }
      have hT_inf : T.Infinite := by
        refine hfib.image ?_
        intro a ha b hb hab
        have ha2 : f' a = L₀ := ha.2
        rw [hf' a ha.1] at ha2
        have haL : L₀ ≤ a := ha2 ▸ (hf a ha.1).2.1
        have hb2 : f' b = L₀ := hb.2
        rw [hf' b hb.1] at hb2
        have hbL : L₀ ≤ b := hb2 ▸ (hf b hb.1).2.1
        dsimp only at hab
        omega
      have hT_fac : ∀ m ∈ T, HasPalFactorization C (wordSlice u' 0 m) := by
        rintro m ⟨n, ⟨hnS', hfn⟩, rfl⟩
        have hfn' : f n hnS' = L₀ := by rw [← hf' n hnS']; exact hfn
        have h1 := (hf n hnS').2.2.2
        have hle : L₀ ≤ n := by rw [← hfn']; exact (hf n hnS').2.1
        have hslice : wordSlice u' 0 (n - L₀) = wordSlice u L₀ n := by
          apply List.ext_getElem
          · simp [wordSlice_length]
          · intro i hi1 hi2
            rw [wordSlice_getElem, wordSlice_getElem]
            simp only [u', Nat.zero_add]
        rw [hslice]
        exact hfn' ▸ h1
      rcases ih u' T hT_inf hT_fac with ⟨k', hk'⟩
      refine ⟨L₀ + k', hk'.mono ?_⟩
      rintro M ⟨hMpos, hMpal⟩
      refine ⟨hMpos, ?_⟩
      have hslice : wordSlice u (L₀ + k') (L₀ + k' + M) = wordSlice u' k' (k' + M) := by
        apply List.ext_getElem
        · simp [wordSlice_length]
        · intro i hi1 hi2
          rw [wordSlice_getElem, wordSlice_getElem]
          simp only [u']
          congr 1
          omega
      rwa [hslice]

lemma fpz_inf_pal_prefixes {α : Type} {u : ℕ → α} (h : BoundedPrefixPalLength u) :
    ∃ k, { L : ℕ | 0 < L ∧ IsPal (wordSlice u k (k + L)) }.Infinite := by
  rcases h with ⟨C, hC⟩
  exact fpz_inf_pal_prefixes_aux C u Set.univ Set.infinite_univ (fun n _ => by
    rw [wordSlice_zero]; exact hC n)

lemma lowOrder_reduction {β : Type} :
    ∀ N (q : List β), q.length ≤ N → (hne : q ≠ []) → IsPal q →
      let d := Nat.find (exists_period_self hne)
      ∃ q', q' <+: q ∧ IsLowOrderPal q' ∧ d ≤ q'.length := by
  intro N
  induction N with
  | zero =>
    intro q hlen hne _
    have : q.length = 0 := by omega
    exact absurd (List.length_eq_zero_iff.mp this) hne
  | succ N ih =>
    intro q hlen hne hpal
    dsimp only
    set d := Nat.find (exists_period_self hne)
    have hd_per : HasPeriod q d := Nat.find_spec (exists_period_self hne)
    have hd_min : ∀ d' < d, ¬ HasPeriod q d' := fun d' hd' => Nat.find_min (exists_period_self hne) hd'
    have hd_pos : 0 < d := hd_per.1
    by_cases hord : q.length < 3 * d
    · refine ⟨q, List.prefix_rfl, ⟨hne, hpal, fun p hp => ?_⟩, ?_⟩
      · have hdp : d ≤ p := by
          by_contra hlt
          exact hd_min p (Nat.lt_of_not_le hlt) hp
        omega
      · by_contra hlt
        have hlt' : q.length < d := Nat.lt_of_not_le hlt
        have hself : HasPeriod q q.length := ⟨List.length_pos_of_ne_nil hne, fun i hi => by omega⟩
        exact hd_min q.length hlt' hself
    · have h3d : 3 * d ≤ q.length := Nat.le_of_not_lt hord
      let q₁ := q.take (q.length - d)
      have hq₁_len : q₁.length = q.length - d := by simp [q₁]
      have hq₁_ne : q₁ ≠ [] := by
        rw [← List.length_eq_zero_iff.ne]
        omega
      have hq₁_pal : IsPal q₁ := pal_prefix_of_period hpal hd_per (by omega)
      have hq₁_per : HasPeriod q₁ d := hasPeriod_take hd_per
      have hd_eq : Nat.find (exists_period_self hq₁_ne) = d := by
        apply le_antisymm
        · exact Nat.find_le hq₁_per
        · by_contra hlt
          set d' := Nat.find (exists_period_self hq₁_ne)
          have hd'_lt : d' < d := Nat.lt_of_not_le hlt
          have hd'_per : HasPeriod q₁ d' := Nat.find_spec (exists_period_self hq₁_ne)
          have hfw := fine_wilf hd'_per hq₁_per (by
            have : Nat.gcd d' d ≥ 1 := Nat.gcd_pos_of_pos_right d' hd_pos
            omega)
          set g := Nat.gcd d' d
          have hg_lt : g < d := lt_of_le_of_lt (Nat.gcd_le_left d hd'_per.1) hd'_lt
          have hg_dvd : g ∣ d := Nat.gcd_dvd_right d' d
          have hq_g : HasPeriod q g := by
            refine ⟨hfw.1, fun i hi => ?_⟩
            have hi_mod_lt : i % d < q₁.length := by
              have := Nat.mod_lt i hd_pos
              omega
            have hig_mod_lt : (i + g) % d < q₁.length := by
              have := Nat.mod_lt (i + g) hd_pos
              omega
            have hmod_g : (i % d) % g = ((i + g) % d) % g := by
              rw [Nat.mod_mod_of_dvd _ hg_dvd, Nat.mod_mod_of_dvd _ hg_dvd]
              rw [Nat.add_mod_right]
            have h1 : q[i] = q[i % d] :=
              hasPeriod_eq_of_mod hd_per (by omega) (by omega) (Nat.mod_mod i d).symm
            have h2 : q[i % d]'(by omega) = q₁[i % d]'hi_mod_lt :=
              (List.getElem_take : _).symm
            have h3 : q₁[i % d]'hi_mod_lt = q₁[(i + g) % d]'hig_mod_lt :=
              hasPeriod_eq_of_mod hfw hi_mod_lt hig_mod_lt hmod_g
            have h4 : q₁[(i + g) % d]'hig_mod_lt = q[(i + g) % d]'(by omega) :=
              List.getElem_take
            have h5 : q[(i + g) % d]'(by omega) = q[i + g] :=
              hasPeriod_eq_of_mod hd_per (by omega) hi (Nat.mod_mod (i + g) d)
            exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
          exact hd_min g hg_lt hq_g
      rcases ih q₁ (by omega) hq₁_ne hq₁_pal with ⟨q', hq'_pref, hq'_lo, hq'_d⟩
      rw [hd_eq] at hq'_d
      exact ⟨q', hq'_pref.trans (List.take_prefix _ _), hq'_lo, hq'_d⟩

lemma inf_lowOrder_of_aperiodic {α : Type} {u : ℕ → α} (hnper : ¬ UltPeriodic u)
    {k : ℕ} (hinf : { L : ℕ | 0 < L ∧ IsPal (wordSlice u k (k + L)) }.Infinite) :
    { L : ℕ | IsLowOrderPal (wordSlice u k (k + L)) }.Infinite := by
  by_contra hfin
  have hfin' : { L : ℕ | IsLowOrderPal (wordSlice u k (k + L)) }.Finite := Set.not_infinite.mp hfin
  let M := hfin'.toFinset.sup id
  let S := { L : ℕ | 0 < L ∧ IsPal (wordSlice u k (k + L)) }
  have hper_bound : ∀ L ∈ S, ∃ d ∈ Finset.Icc 1 M, HasPeriod (wordSlice u k (k + L)) d := by
    intro L ⟨hLpos, hLpal⟩
    let q := wordSlice u k (k + L)
    have hq_ne : q ≠ [] := by
      rw [← List.length_eq_zero_iff.ne, wordSlice_length]
      omega
    have hred := lowOrder_reduction q.length q le_rfl hq_ne hLpal
    dsimp only at hred
    rcases hred with ⟨q', hq'_pref, hq'_lo, hq'_d⟩
    set d := Nat.find (exists_period_self hq_ne)
    have hd_per : HasPeriod q d := Nat.find_spec (exists_period_self hq_ne)
    have hq'_eq : wordSlice u k (k + q'.length) = q' := by
      have hlen : q'.length ≤ L := by
        have := List.IsPrefix.length_le hq'_pref
        simpa [q, wordSlice_length] using this
      have htake : q.take q'.length = q' := by
        rcases hq'_pref with ⟨r, hr⟩
        rw [← hr, List.take_left]
      rw [← htake]
      apply List.ext_getElem
      · simp [q, wordSlice_length]
      · intro i hi1 hi2
        rw [List.getElem_take, wordSlice_getElem, wordSlice_getElem]
    have hmem : q'.length ∈ hfin'.toFinset := by
      rw [Set.Finite.mem_toFinset]
      change IsLowOrderPal (wordSlice u k (k + q'.length))
      rwa [hq'_eq]
    have hq'_le_M : q'.length ≤ M := Finset.le_sup (f := id) hmem
    refine ⟨d, Finset.mem_Icc.mpr ⟨hd_per.1, hq'_d.trans hq'_le_M⟩, hd_per⟩
  have hsub : S ⊆ ⋃ d ∈ (Finset.Icc 1 M : Finset ℕ), { L ∈ S | HasPeriod (wordSlice u k (k + L)) d } := by
    intro L hL
    rcases hper_bound L hL with ⟨d, hd, hper⟩
    exact Set.mem_biUnion hd ⟨hL, hper⟩
  have hex : ∃ d ∈ (Finset.Icc 1 M : Finset ℕ), { L ∈ S | HasPeriod (wordSlice u k (k + L)) d }.Infinite := by
    by_contra hall
    push Not at hall
    exact hinf (((Finset.Icc 1 M).finite_toSet.biUnion hall).subset hsub)
  rcases hex with ⟨d, hd, hS_d⟩
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  apply hnper
  refine ⟨k, d, hd_pos, fun n hn => ?_⟩
  have hexL : ∃ L ∈ { L ∈ S | HasPeriod (wordSlice u k (k + L)) d }, n - k + d < L := by
    by_contra hle
    push Not at hle
    exact hS_d ((Set.finite_le_nat (n - k + d)).subset hle)
  rcases hexL with ⟨L, ⟨_, hper⟩, hL⟩
  have hget := hper.2 (n - k) (by rw [wordSlice_length]; omega)
  rw [wordSlice_getElem, wordSlice_getElem] at hget
  have h1 : k + (n - k) = n := by omega
  have h2 : k + (n - k + d) = n + d := by omega
  rw [h1, h2] at hget
  exact hget.symm

/-- Interleave `none` at even positions and `some (u (n / 2))` at odd positions. -/
def padWord {α : Type} (u : ℕ → α) (n : ℕ) : Option α :=
  if n % 2 = 0 then none else some (u (n / 2))

/-- Pad a finite list `w` by inserting `none` before/after each element. -/
def padList {α : Type} (w : List α) : List (Option α) :=
  List.ofFn fun i : Fin (2 * w.length + 1) =>
    if h : i.val % 2 = 0 then none
    else some (w[i.val / 2]'(Nat.div_lt_of_lt_mul (by have := i.isLt; omega)))

@[simp]
lemma padList_length {α : Type} (w : List α) :
    (padList w).length = 2 * w.length + 1 := by
  simp [padList]

lemma padList_getElem {α : Type} (w : List α) {i : ℕ} (hi : i < (padList w).length) :
    (padList w)[i] = if h : i % 2 = 0 then none
      else some (w[i / 2]'(Nat.div_lt_of_lt_mul (by rw [padList_length] at hi; omega))) := by
  simp only [padList, List.getElem_ofFn]

lemma wordSlice_padWord {α : Type} (u : ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    wordSlice (padWord u) (2 * i) (2 * j + 1) = padList (wordSlice u i j) := by
  apply List.ext_getElem
  · simp [wordSlice_length, padList_length]; omega
  · intro k hk1 hk2
    rw [wordSlice_getElem, padList_getElem]
    simp only [padWord]
    have hmod : (2 * i + k) % 2 = k % 2 := by omega
    rw [hmod]
    split_ifs with hk
    · rfl
    · congr 1
      rw [wordSlice_getElem]
      congr 1
      omega

lemma padList_take {α : Type} (w : List α) {L : ℕ} (_hL : L ≤ w.length) :
    (padList w).take (2 * L + 1) = padList (w.take L) := by
  apply List.ext_getElem
  · simp [padList_length]
  · intro k hk1 hk2
    rw [List.getElem_take, padList_getElem, padList_getElem]
    split_ifs with hk
    · rfl
    · congr 1
      rw [List.getElem_take]

lemma padList_isPal {α : Type} {w : List α} (hw : IsPal w) : IsPal (padList w) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_reverse, padList_length] at hi1 hi2
    rw [List.getElem_reverse, padList_getElem, padList_getElem]
    simp only [padList_length]
    have hpar : (2 * w.length + 1 - 1 - i) % 2 = i % 2 := by omega
    split_ifs with hm1 hm2
    · rfl
    · omega
    · omega
    · congr 1
      have hidx : (2 * w.length + 1 - 1 - i) / 2 = w.length - 1 - i / 2 := by omega
      have h1 := @list_getElem_congr _ w ((2 * w.length + 1 - 1 - i) / 2) (w.length - 1 - i / 2)
        (by omega) (by omega) hidx
      have h2 := (pal_getElem hw (by omega : i / 2 < w.length)).symm
      exact h1.trans h2

lemma padList_isLowOrderPal {α : Type} {w : List α} (hw : IsLowOrderPal w) :
    IsLowOrderPal (padList w) := by
  refine ⟨by rw [← List.length_pos_iff_ne_nil, padList_length]; omega, padList_isPal hw.2.1,
    fun p hp => ?_⟩
  rw [padList_length]
  by_cases hbig : 2 * w.length + 1 ≤ p
  · omega
  have hp_lt : p < 2 * w.length + 1 := Nat.lt_of_not_le hbig
  have h0 := hp.2 0 (by rw [padList_length]; omega)
  rw [padList_getElem, padList_getElem] at h0
  simp only [Nat.zero_mod] at h0
  have hp_even : p % 2 = 0 := by
    by_contra hodd
    simp [hodd] at h0
  let q := p / 2
  have hq_pos : 0 < q := by have := hp.1; omega
  have hp_eq : p = 2 * q := by omega
  have hw_per : HasPeriod w q := by
    refine ⟨hq_pos, fun i hi => ?_⟩
    have hget := hp.2 (2 * i + 1) (by rw [padList_length]; omega)
    rw [padList_getElem, padList_getElem] at hget
    have hm1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have hm2 : (2 * i + 1 + p) % 2 ≠ 0 := by omega
    simp only [hm1, hm2] at hget
    have hd1 : (2 * i + 1) / 2 = i := by omega
    have hd2 : (2 * i + 1 + p) / 2 = i + q := by omega
    have hsome := Option.some.inj hget
    exact (@list_getElem_congr _ w i ((2 * i + 1) / 2) (by omega) (by omega) hd1.symm).trans
      (hsome.trans (@list_getElem_congr _ w ((2 * i + 1 + p) / 2) (i + q) (by omega) (by omega) hd2))
  have hord := hw.2.2 q hw_per
  omega

lemma padList_lowOrderCount {α : Type} (w : List α) :
    lowOrderCount w ≤ lowOrderCount (padList w) := by
  unfold lowOrderCount
  refine Finset.card_le_card_of_injOn (fun L => 2 * L + 1) ?_ ?_
  · intro L hL
    simp only [lowOrderLengths, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hL ⊢
    refine ⟨⟨by omega, by rw [padList_length]; omega⟩, ?_⟩
    rw [padList_take w hL.1.2]
    exact padList_isLowOrderPal hL.2
  · intro a _ b _ hab
    dsimp only at hab
    omega

lemma exists_ordinary_padded_factor {α : Type} {u : ℕ → α}
    (hpal : BoundedPrefixPalLength u) (hnper : ¬ UltPeriodic u) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ (K a' b' offset h : ℕ) (z' z : List (Option α)),
      (∀ i j, HasPalFactorization K (wordSlice u i j)) ∧
      a' ≤ b' ∧
      z' = wordSlice (padWord u) (2 * a') (2 * b' + 1) ∧
      Odd z'.length ∧
      (∀ i (hi : i < z'.length), z'[i] = none ↔ Even i) ∧
      (offset = 0 ∨ offset = 1) ∧
      z'.length = z.length + 2 * offset ∧
      offset + z.length ≤ z'.length ∧
      z = listSlice z' offset (offset + z.length) ∧
      IsLowOrderPal z ∧
      lowOrderCount z = h ∧
      h₀ ≤ h ∧
      (∀ i j, i < j → j ≤ z'.length → lowOrderCount (listSlice z' i j) ≤ h) := by
  rcases bounded_factor_of_bounded_prefix hpal with ⟨K, hK⟩
  rcases fpz_inf_pal_prefixes hpal with ⟨k, hinf_pal⟩
  have hinf_lo := inf_lowOrder_of_aperiodic hnper hinf_pal
  rcases hinf_lo.exists_subset_card_eq h₀ with ⟨S₀, hS₀_sub, hS₀_card⟩
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let L₀ := S₀.max' hS₀_ne
  have hL₀_mem : L₀ ∈ S₀ := Finset.max'_mem S₀ hS₀_ne
  have hL₀_lo : IsLowOrderPal (wordSlice u k (k + L₀)) := hS₀_sub hL₀_mem
  have hL₀_pos : 0 < L₀ := by
    have := List.length_pos_of_ne_nil hL₀_lo.1
    rw [wordSlice_length] at this
    omega
  let w₀ := wordSlice u k (k + L₀)
  have hw₀_count : h₀ ≤ lowOrderCount w₀ := by
    rw [← hS₀_card]
    refine Finset.card_le_card fun L hL => ?_
    have hL_lo : IsLowOrderPal (wordSlice u k (k + L)) := hS₀_sub hL
    have hL_pos : 0 < L := by
      have := List.length_pos_of_ne_nil hL_lo.1
      rw [wordSlice_length] at this
      omega
    have hL_le : L ≤ L₀ := Finset.le_max' S₀ L hL
    simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc, w₀, wordSlice_length]
    refine ⟨⟨hL_pos, by omega⟩, ?_⟩
    have htake : w₀.take L = wordSlice u k (k + L) := by
      apply List.ext_getElem
      · simp [w₀, wordSlice_length]; omega
      · intro i hi1 hi2
        rw [List.getElem_take, wordSlice_getElem, wordSlice_getElem]
    rwa [htake]
  let z₀ := padList w₀
  have hz₀_len : z₀.length = 2 * L₀ + 1 := by simp [z₀, padList_length, w₀, wordSlice_length]
  have hz₀_eq : z₀ = wordSlice (padWord u) (2 * k) (2 * (k + L₀) + 1) := by
    simpa [z₀, w₀] using (wordSlice_padWord u (by omega : k ≤ k + L₀)).symm
  have hz₀_none : ∀ i (hi : i < z₀.length), z₀[i] = none ↔ Even i := by
    intro i hi
    simp only [z₀, padList_getElem]
    split_ifs with hm
    · simp [Nat.even_iff.mpr hm]
    · simp [Nat.even_iff, hm]
  have hz₀_count : h₀ ≤ lowOrderCount z₀ := hw₀_count.trans (padList_lowOrderCount w₀)
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range (z₀.length + 1) ×ˢ Finset.range (z₀.length + 1)).filter (fun p => p.1 < p.2)
  have hpairs_ne : pairs.Nonempty := ⟨(0, z₀.length), by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega⟩
  rcases Finset.exists_max_image pairs (fun p => lowOrderCount (listSlice z₀ p.1 p.2)) hpairs_ne with
    ⟨⟨a, b⟩, hab_mem, hab_max⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab_mem
  rcases hab_mem with ⟨⟨ha_le, hb_le⟩, hab_lt⟩
  let v := listSlice z₀ a b
  have hv_ne : v ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, listSlice_length _ hab_lt.le (by omega)]
    omega
  have hv_lo_ne : (lowOrderLengths v).Nonempty := ⟨1, one_mem_lowOrderLengths hv_ne⟩
  let L_max := (lowOrderLengths v).max' hv_lo_ne
  have hL_max_mem : L_max ∈ lowOrderLengths v := Finset.max'_mem _ hv_lo_ne
  simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc] at hL_max_mem
  have hv_len : v.length = b - a := listSlice_length _ hab_lt.le (by omega)
  let z := v.take L_max
  have hz_lo : IsLowOrderPal z := hL_max_mem.2
  have hz_eq : z = listSlice z₀ a (a + L_max) := by
    simp only [z, v, listSlice]
    rw [List.take_take]
    congr 1
    have : L_max ≤ b - a := by rw [← hv_len]; exact hL_max_mem.1.2
    omega
  have hz_count_ge : lowOrderCount v ≤ lowOrderCount z := by
    refine Finset.card_le_card fun L hL => ?_
    have hL_le : L ≤ L_max := Finset.le_max' _ L hL
    simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc] at hL ⊢
    have hz_len : z.length = L_max := by
      rw [List.length_take]; exact Nat.min_eq_left hL_max_mem.1.2
    refine ⟨⟨hL.1.1, by rw [hz_len]; exact hL_le⟩, ?_⟩
    simpa only [z, List.take_take, Nat.min_eq_left hL_le] using hL.2
  have h_all_le : ∀ i j, i < j → j ≤ z₀.length →
      lowOrderCount (listSlice z₀ i j) ≤ lowOrderCount z := by
    intro i j hij hj
    have hmem : (i, j) ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    exact (hab_max (i, j) hmem).trans hz_count_ge
  have hz_max : lowOrderCount z₀ ≤ lowOrderCount z := by
    have hfull : listSlice z₀ 0 z₀.length = z₀ := listSlice_full z₀
    rw [← hfull]
    exact h_all_le 0 z₀.length (by omega) le_rfl
  have hz_count_h0 : h₀ ≤ lowOrderCount z := hz₀_count.trans hz_max
  have haL_le : a + L_max ≤ b := by omega
  have haL_le_z0 : a + L_max ≤ z₀.length := by omega
  have hz_len : z.length = L_max := by
    rw [hz_eq, listSlice_length _ (by omega) haL_le_z0]
    omega
  have hz_none_end : z₀[a]'(by omega) = z₀[a + L_max - 1]'(by omega) := by
    have h1 : z[0]'(by omega) = z[z.length - 1]'(by omega) := pal_getElem hz_lo.2.1 (by omega)
    have hz_len_eq : (listSlice z₀ a (a + L_max)).length = L_max := by
      rw [listSlice_length _ (by omega) haL_le_z0]; omega
    have h2 : z[0]'(by omega) = z₀[a]'(by omega) := by
      have hz0 : z[0]'(by omega) = (listSlice z₀ a (a + L_max))[0]'(by rw [hz_len_eq]; omega) := by
        simp only [hz_eq]
      exact hz0.trans (listSlice_getElem z₀ (by rw [hz_len_eq]; omega) (by omega))
    have h3 : z[z.length - 1]'(by omega) = z₀[a + L_max - 1]'(by omega) := by
      have hk_len : z.length - 1 < (listSlice z₀ a (a + L_max)).length := by
        rw [hz_len_eq, hz_len]; omega
      have hget := listSlice_getElem z₀ hk_len (by rw [hz_len]; omega : a + (z.length - 1) < z₀.length)
      have hidx : a + (z.length - 1) = a + L_max - 1 := by omega
      have hz_last : z[z.length - 1]'(by omega) =
          (listSlice z₀ a (a + L_max))[z.length - 1]'hk_len := by
        simp only [hz_eq]
      exact hz_last.trans (hget.trans (@list_getElem_congr _ z₀ (a + (z.length - 1)) (a + L_max - 1)
        (by rw [hz_len]; omega) (by omega) hidx))
    exact h2.symm.trans (h1.trans h3)
  have hpar_eq : Even a ↔ Even (a + L_max - 1) := by
    rw [← hz₀_none a (by omega), ← hz₀_none (a + L_max - 1) (by omega), hz_none_end]
  by_cases ha_even : Even a
  · have haL_even : Even (a + L_max - 1) := hpar_eq.mp ha_even
    rcases ha_even with ⟨a_half, ha_half⟩
    have haL_odd : ∃ b_half, a + L_max = 2 * b_half + 1 := by
      rcases haL_even with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      omega
    rcases haL_odd with ⟨b_half, hb_half⟩
    have hab_half : a_half ≤ b_half := by omega
    refine ⟨K, k + a_half, k + b_half, 0, lowOrderCount z, z, z, hK, by omega, ?_, ?_, ?_,
      Or.inl rfl, by simp, by omega, ?_, hz_lo, rfl, hz_count_h0, ?_⟩
    · rw [hz_eq, hz₀_eq, listSlice_wordSlice _ (by omega) (by rw [hz₀_eq, wordSlice_length] at haL_le_z0; omega)]
      congr 1 <;> omega
    · rw [hz_len]; exact ⟨b_half - a_half, by omega⟩
    · intro i hi
      have hlen_sub : i < (listSlice z₀ a (a + L_max)).length := by
        rw [listSlice_length _ (by omega) haL_le_z0]; omega
      have hzi : z[i] = (listSlice z₀ a (a + L_max))[i]'hlen_sub := by simp only [hz_eq]
      rw [hzi, listSlice_getElem _ hlen_sub (by omega), hz₀_none _ (by omega)]
      have h1 : a = 2 * a_half := by omega
      rw [h1]
      simp [Nat.even_add]
    · simp [listSlice_full]
    · intro i j hij hj
      have hj' : a + j ≤ z₀.length := by omega
      rw [hz_eq, listSlice_listSlice _ hij.le (by omega), ← hz_eq]
      exact h_all_le (a + i) (a + j) (by omega) hj'
  · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_even
    have ha_ge1 : 1 ≤ a := by rcases ha_odd with ⟨r, rfl⟩; omega
    have haL_odd : ¬ Even (a + L_max - 1) := fun h => ha_even (hpar_eq.mpr h)
    have haL_lt : a + L_max < z₀.length := by
      by_contra hge
      have heq : a + L_max = z₀.length := by omega
      apply haL_odd
      rw [heq, hz₀_len]
      exact ⟨L₀, by omega⟩
    rcases ha_odd with ⟨a_half, ha_half⟩
    have haL_even : Even (a + L_max) := by
      have : Odd (a + L_max - 1) := Nat.not_even_iff_odd.mp haL_odd
      rcases this with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    rcases haL_even with ⟨b_half, hb_half⟩
    let z' := listSlice z₀ (a - 1) (a + L_max + 1)
    have hz'_len : z'.length = a + L_max + 1 - (a - 1) :=
      listSlice_length _ (by omega) (by omega)
    refine ⟨K, k + a_half, k + b_half, 1, lowOrderCount z, z', z, hK, by omega, ?_, ?_, ?_,
      Or.inr rfl, by rw [hz'_len, hz_len]; omega, by omega, ?_, hz_lo, rfl, hz_count_h0, ?_⟩
    · simp only [z']
      rw [hz₀_eq, listSlice_wordSlice _ (by omega) (by rw [hz₀_eq, wordSlice_length] at haL_lt; omega)]
      congr 1 <;> omega
    · rw [hz'_len]; refine ⟨b_half - a_half, by omega⟩
    · intro i hi
      have hi' : i < a + L_max + 1 - (a - 1) := by rw [hz'_len] at hi; exact hi
      simp only [z'] at hi ⊢
      rw [listSlice_getElem _ hi (by omega), hz₀_none _ (by omega)]
      have hpar : Even (a - 1 + i) ↔ Even i := by
        have h1 : a - 1 = 2 * a_half := by omega
        rw [h1]
        simp [Nat.even_add]
      exact hpar
    · rw [hz_len]
      simp only [z']
      rw [hz_eq, listSlice_listSlice _ (by omega) (by omega)]
      congr 1 <;> omega
    · intro i j hij hj
      have hj_le : j ≤ a + L_max + 1 - (a - 1) := by rw [hz'_len] at hj; exact hj
      simp only [z']
      rw [listSlice_listSlice _ hij.le (by omega)]
      exact h_all_le (a - 1 + i) (a - 1 + j) (by omega) (by omega)

/-! ## Pillar 4: Binary Tree `CB`, Sparsity, NPS Counting, and Contradiction -/

lemma finset_sort_strictMono (s : Finset ℕ) :
    ∀ (i j : ℕ) (hij : i < j) (hj : j < (s.sort (· ≤ ·)).length),
      (s.sort (· ≤ ·))[i]'(by omega) < (s.sort (· ≤ ·))[j]'hj := by
  have hsort : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnodup : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
  intro i j hij hj
  have hi : i < (s.sort (· ≤ ·)).length := by omega
  have hle : (s.sort (· ≤ ·))[i]'hi ≤ (s.sort (· ≤ ·))[j]'hj :=
    List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hne : (s.sort (· ≤ ·))[i]'hi ≠ (s.sort (· ≤ ·))[j]'hj := by
    intro heq
    have hinj : (⟨i, hi⟩ : Fin (s.sort (· ≤ ·)).length) = ⟨j, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) heq
    simp only [Fin.mk.injEq] at hinj
    omega
  omega

/-- One subdivision step on a list of disjoint intervals, replacing `(l, r)` by its
left and right prefixes/suffixes of length `L_next`. -/
def treeStep (L_next : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (l, r) :: rest => (l, l + L_next) :: (r - L_next, r) :: treeStep L_next rest

lemma treeStep_length (L_next : ℕ) (xs : List (ℕ × ℕ)) :
    (treeStep L_next xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [treeStep]
  | cons p rest ih => simp [treeStep, ih]; omega

lemma treeStep_mem (L_next : ℕ) (xs : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ treeStep L_next xs ↔
      ∃ q ∈ xs, p = (q.1, q.1 + L_next) ∨ p = (q.2 - L_next, q.2) := by
  induction xs with
  | nil => simp [treeStep]
  | cons q rest ih =>
    cases q with
    | mk l r =>
      simp only [treeStep, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨q', hq', hp⟩)
        · exact ⟨(l, r), Or.inl rfl, Or.inl rfl⟩
        · exact ⟨(l, r), Or.inl rfl, Or.inr rfl⟩
        · exact ⟨q', Or.inr hq', hp⟩
      · rintro ⟨q', (rfl | hq'), (rfl | rfl)⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q', hq', Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨q', hq', Or.inr rfl⟩)

lemma treeStep_getElem_even (L_next : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (k : ℕ) (hk : k < xs.length),
      (treeStep L_next xs)[2 * k]'(by rw [treeStep_length]; omega) =
        ((xs[k]).1, (xs[k]).1 + L_next) := by
  intro xs
  induction xs with
  | nil => intro k hk; simp at hk
  | cons q rest ih =>
    intro k hk
    cases k with
    | zero => cases q; simp [treeStep]
    | succ k =>
      cases q with
      | mk l r =>
        simpa [treeStep, Nat.mul_succ, Nat.add_assoc] using ih k (by simpa using hk)

lemma treeStep_getElem_odd (L_next : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (k : ℕ) (hk : k < xs.length),
      (treeStep L_next xs)[2 * k + 1]'(by rw [treeStep_length]; omega) =
        ((xs[k]).2 - L_next, (xs[k]).2) := by
  intro xs
  induction xs with
  | nil => intro k hk; simp at hk
  | cons q rest ih =>
    intro k hk
    cases k with
    | zero => cases q; simp [treeStep]
    | succ k =>
      cases q with
      | mk l r =>
        simpa [treeStep, Nat.mul_succ, Nat.add_assoc] using ih k (by simpa using hk)

/-- Top-down binary tree of intervals in `z` at depth `d` (`0 ≤ d < m`). -/
def treeLevel (len : ℕ → ℕ) (m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, len (m - 1))]
  | d + 1 => treeStep (len (m - 2 - d)) (treeLevel len m d)

lemma treeLevel_length (len : ℕ → ℕ) (m d : ℕ) :
    (treeLevel len m d).length = 2 ^ d := by
  induction d with
  | zero => simp [treeLevel]
  | succ d ih => simp [treeLevel, treeStep_length, ih, Nat.pow_succ, Nat.mul_comm]

lemma treeLevel_props {β : Type} (z : List β) (len : ℕ → ℕ) (m : ℕ) (_hm : 1 ≤ m)
    (hlen_le : ∀ i < m, len i ≤ z.length)
    (hlen_pal : ∀ i < m, IsPal (z.take (len i)))
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    ∀ d, d < m →
      ∀ p ∈ treeLevel len m d,
        p.2 - p.1 = len (m - 1 - d) ∧
        p.2 ≤ z.length ∧
        listSlice z p.1 p.2 = z.take (len (m - 1 - d)) := by
  intro d
  induction d with
  | zero =>
    intro hd p hp
    simp only [treeLevel, List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, hlen_le (m - 1) (by omega), ?_⟩
    simpa [Nat.sub_zero] using listSlice_take z (len (m - 1))
  | succ d ih =>
    intro hd p hp
    simp only [treeLevel, treeStep_mem] at hp
    rcases hp with ⟨⟨l, r⟩, hmem, hp_eq⟩
    have hih := ih (by omega) (l, r) hmem
    dsimp only at hih
    rcases hih with ⟨hrl, hr_le, hslice⟩
    have hdoub := hlen_double (m - 2 - d) (by omega)
    have hidx : m - 2 - d + 1 = m - 1 - d := by omega
    rw [hidx] at hdoub
    have hle_len : len (m - 2 - d) ≤ len (m - 1 - d) := by omega
    have hsub : m - 1 - (d + 1) = m - 2 - d := by omega
    rw [hsub]
    rcases hp_eq with rfl | rfl
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
      dsimp only
      have : listSlice z l (l + len (m - 2 - d)) =
          (listSlice z l r).take (len (m - 2 - d)) := by
        simp only [listSlice, List.take_take]
        congr 1; omega
      rw [this, hslice, List.take_take, Nat.min_eq_left hle_len]
    · refine ⟨by dsimp only; omega, hr_le, ?_⟩
      dsimp only
      have hsub2 : listSlice z (r - len (m - 2 - d)) r =
          listSlice (listSlice z l r) (len (m - 1 - d) - len (m - 2 - d)) (len (m - 1 - d)) := by
        rw [listSlice_listSlice _ (by omega) (by omega)]
        congr 1 <;> omega
      rw [hsub2, hslice]
      have hcur_len : (z.take (len (m - 1 - d))).length = len (m - 1 - d) := by
        rw [List.length_take]; exact Nat.min_eq_left (hlen_le (m - 1 - d) (by omega))
      have hpref : z.take (len (m - 2 - d)) <+: z.take (len (m - 1 - d)) := by
        have htake : z.take (len (m - 2 - d)) =
            (z.take (len (m - 1 - d))).take (len (m - 2 - d)) := by
          rw [List.take_take, Nat.min_eq_left hle_len]
        rw [htake]
        exact List.take_prefix _ _
      have hsuf := pal_suffix_eq_prefix (hlen_pal (m - 1 - d) (by omega)) hpref
        (hlen_pal (m - 2 - d) (by omega))
      have hnext_len : (z.take (len (m - 2 - d))).length = len (m - 2 - d) := by
        rw [List.length_take]; exact Nat.min_eq_left (hlen_le (m - 2 - d) (by omega))
      rw [hcur_len, hnext_len] at hsuf
      exact hsuf

lemma treeLevel_width (len : ℕ → ℕ) (m : ℕ)
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    ∀ d, d < m → ∀ p ∈ treeLevel len m d, p.2 - p.1 = len (m - 1 - d) := by
  intro d
  induction d with
  | zero =>
    intro hd p hp
    simp only [treeLevel, List.mem_singleton] at hp
    subst hp
    simp
  | succ d ih =>
    intro hd p hp
    simp only [treeLevel, treeStep_mem] at hp
    rcases hp with ⟨⟨l, r⟩, hmem, (rfl | rfl)⟩
    · have hih := ih (by omega) (l, r) hmem
      dsimp only at hih ⊢
      have := hlen_double (m - 2 - d) (by omega)
      have hidx : m - 2 - d + 1 = m - 1 - d := by omega
      rw [hidx] at this
      have hsub : m - 1 - (d + 1) = m - 2 - d := by omega
      rw [hsub]
      omega
    · have hih := ih (by omega) (l, r) hmem
      dsimp only at hih ⊢
      have := hlen_double (m - 2 - d) (by omega)
      have hidx : m - 2 - d + 1 = m - 1 - d := by omega
      rw [hidx] at this
      have hsub : m - 1 - (d + 1) = m - 2 - d := by omega
      rw [hsub]
      omega

lemma treeLevel_disjoint (len : ℕ → ℕ) (m : ℕ)
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    ∀ d (_hd : d < m) (i j : ℕ) (hij : i < j) (hj : j < (treeLevel len m d).length),
      ((treeLevel len m d)[i]'(by omega)).2 ≤ ((treeLevel len m d)[j]'hj).1 := by
  intro d
  induction d with
  | zero =>
    intro hd i j hij hj
    simp [treeLevel] at hj
    omega
  | succ d ih =>
    intro hd i j hij hj
    have hj_prev : j / 2 < (treeLevel len m d).length := by
      rw [treeLevel_length] at hj ⊢
      rw [Nat.pow_succ, Nat.mul_comm] at hj
      omega
    have hi_prev : i / 2 < (treeLevel len m d).length := by omega
    have hL : 2 * len (m - 2 - d) < len (m - 1 - d) := by
      have := hlen_double (m - 2 - d) (by omega)
      have hidx : m - 2 - d + 1 = m - 1 - d := by omega
      rwa [hidx] at this
    have hwi : ((treeLevel len m d)[i / 2]'hi_prev).2 - ((treeLevel len m d)[i / 2]'hi_prev).1 =
        len (m - 1 - d) :=
      treeLevel_width len m hlen_double d (by omega) _ (List.getElem_mem _)
    have hwj : ((treeLevel len m d)[j / 2]'hj_prev).2 - ((treeLevel len m d)[j / 2]'hj_prev).1 =
        len (m - 1 - d) :=
      treeLevel_width len m hlen_double d (by omega) _ (List.getElem_mem _)
    have hi_bounds :
        ((treeLevel len m d)[i / 2]'hi_prev).1 ≤ ((treeLevel len m (d + 1))[i]'(by omega)).1 ∧
        ((treeLevel len m (d + 1))[i]'(by omega)).2 ≤ ((treeLevel len m d)[i / 2]'hi_prev).2 := by
      rcases Nat.mod_two_eq_zero_or_one i with hm | hm
      · have heq : i = 2 * (i / 2) := by omega
        have hget := treeStep_getElem_even (len (m - 2 - d)) (treeLevel len m d) (i / 2) hi_prev
        have hcongr : (treeLevel len m (d + 1))[i]'(by omega) =
            (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (i / 2)]'(by rw [treeStep_length]; omega) := by
          simp only [treeLevel]; congr 1
        rw [hcongr, hget]
        dsimp only; omega
      · have heq : i = 2 * (i / 2) + 1 := by omega
        have hget := treeStep_getElem_odd (len (m - 2 - d)) (treeLevel len m d) (i / 2) hi_prev
        have hcongr : (treeLevel len m (d + 1))[i]'(by omega) =
            (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (i / 2) + 1]'(by rw [treeStep_length]; omega) := by
          simp only [treeLevel]; congr 1
        rw [hcongr, hget]
        dsimp only; omega
    have hj_bounds :
        ((treeLevel len m d)[j / 2]'hj_prev).1 ≤ ((treeLevel len m (d + 1))[j]'hj).1 ∧
        ((treeLevel len m (d + 1))[j]'hj).2 ≤ ((treeLevel len m d)[j / 2]'hj_prev).2 := by
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · have heq : j = 2 * (j / 2) := by omega
        have hget := treeStep_getElem_even (len (m - 2 - d)) (treeLevel len m d) (j / 2) hj_prev
        have hcongr : (treeLevel len m (d + 1))[j]'hj =
            (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (j / 2)]'(by rw [treeStep_length]; omega) := by
          simp only [treeLevel]; congr 1
        rw [hcongr, hget]
        dsimp only; omega
      · have heq : j = 2 * (j / 2) + 1 := by omega
        have hget := treeStep_getElem_odd (len (m - 2 - d)) (treeLevel len m d) (j / 2) hj_prev
        have hcongr : (treeLevel len m (d + 1))[j]'hj =
            (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (j / 2) + 1]'(by rw [treeStep_length]; omega) := by
          simp only [treeLevel]; congr 1
        rw [hcongr, hget]
        dsimp only; omega
    by_cases hsame : i / 2 = j / 2
    · have hi_even : i = 2 * (i / 2) := by omega
      have hj_odd : j = 2 * (i / 2) + 1 := by omega
      have hge := treeStep_getElem_even (len (m - 2 - d)) (treeLevel len m d) (i / 2) hi_prev
      have hgo := treeStep_getElem_odd (len (m - 2 - d)) (treeLevel len m d) (i / 2) hi_prev
      have hci : (treeLevel len m (d + 1))[i]'(by omega) =
          (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (i / 2)]'(by rw [treeStep_length]; omega) := by
        simp only [treeLevel]; congr 1
      have hcj : (treeLevel len m (d + 1))[j]'hj =
          (treeStep (len (m - 2 - d)) (treeLevel len m d))[2 * (i / 2) + 1]'(by rw [treeStep_length]; omega) := by
        simp only [treeLevel]; congr 1
      rw [hci, hge, hcj, hgo]
      dsimp only
      omega
    · have hlt_div : i / 2 < j / 2 := by omega
      have hih_ij := ih (by omega) (i / 2) (j / 2) hlt_div hj_prev
      exact hi_bounds.2.trans (hih_ij.trans hj_bounds.1)

lemma treeLevel_ancestor (len : ℕ → ℕ) (m : ℕ)
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    ∀ d d', d ≤ d' → d' < m →
      ∀ p ∈ treeLevel len m d', ∃ q ∈ treeLevel len m d, q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  intro d d' hdd' hd'
  induction d' with
  | zero =>
    have : d = 0 := by omega
    subst this
    intro p hp
    exact ⟨p, hp, le_rfl, le_rfl⟩
  | succ d' ih =>
    intro p hp
    rcases eq_or_lt_of_le hdd' with rfl | hlt
    · exact ⟨p, hp, le_rfl, le_rfl⟩
    · simp only [treeLevel, treeStep_mem] at hp
      rcases hp with ⟨q, hq, (rfl | rfl)⟩
      · have hqw := treeLevel_width len m hlen_double d' (by omega) q hq
        have hL := hlen_double (m - 2 - d') (by omega)
        have hidx : m - 2 - d' + 1 = m - 1 - d' := by omega
        rw [hidx] at hL
        rcases ih (by omega) (by omega) q hq with ⟨r, hr, hr1, hr2⟩
        refine ⟨r, hr, hr1, ?_⟩
        dsimp only; omega
      · have hqw := treeLevel_width len m hlen_double d' (by omega) q hq
        have hL := hlen_double (m - 2 - d') (by omega)
        have hidx : m - 2 - d' + 1 = m - 1 - d' := by omega
        rw [hidx] at hL
        rcases ih (by omega) (by omega) q hq with ⟨r, hr, hr1, hr2⟩
        refine ⟨r, hr, ?_, hr2⟩
        dsimp only; omega

lemma treeLevel_parent_sibling (len : ℕ → ℕ) (m : ℕ)
    (_hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    ∀ d (_hd_pos : 0 < d) (_hd_lt : d < m) k (hk : 2 * k + 1 < (treeLevel len m d).length),
      let p1 := (treeLevel len m d)[2 * k]'(by omega)
      let p2 := (treeLevel len m d)[2 * k + 1]'hk
      ∃ q ∈ treeLevel len m (d - 1), q.1 = p1.1 ∧ q.2 = p2.2 := by
  intro d hd_pos hd_lt k hk
  cases d with
  | zero => omega
  | succ d =>
    have hk_prev : k < (treeLevel len m d).length := by
      rw [treeLevel_length] at hk ⊢
      rw [Nat.pow_succ, Nat.mul_comm] at hk
      omega
    refine ⟨(treeLevel len m d)[k], List.getElem_mem _, ?_, ?_⟩
    · have hget := treeStep_getElem_even (len (m - 2 - d)) (treeLevel len m d) k hk_prev
      simpa [treeLevel] using congr_arg Prod.fst hget.symm
    · have hget := treeStep_getElem_odd (len (m - 2 - d)) (treeLevel len m d) k hk_prev
      simpa [treeLevel] using congr_arg Prod.snd hget.symm

lemma treeLevel_fst_inj (len : ℕ → ℕ) (m : ℕ)
    (hlen_pos : ∀ i < m, 1 ≤ len i)
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1))
    (d : ℕ) (hd : d < m) :
    ((treeLevel len m d).map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi_lt : i.val < (treeLevel len m d).length := by simpa using i.isLt
  have hj_lt : j.val < (treeLevel len m d).length := by simpa using j.isLt
  have hij' : ((treeLevel len m d)[i.val]'hi_lt).1 = ((treeLevel len m d)[j.val]'hj_lt).1 := by
    simpa using hij
  by_contra hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt_or with hlt | hlt
  · have hdisj := treeLevel_disjoint len m hlen_double d hd i.val j.val hlt hj_lt
    have hw := treeLevel_width len m hlen_double d hd _ (List.getElem_mem hi_lt)
    have hp := hlen_pos (m - 1 - d) (by omega)
    omega
  · have hdisj := treeLevel_disjoint len m hlen_double d hd j.val i.val hlt hi_lt
    have hw := treeLevel_width len m hlen_double d hd _ (List.getElem_mem hj_lt)
    have hp := hlen_pos (m - 1 - d) (by omega)
    omega

lemma z_binary_tree_sparse {β : Type} (z : List β) (len : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hlen0 : len 0 = 1)
    (hlen_pos : ∀ i < m, 1 ≤ len i)
    (hlen_le : ∀ i < m, len i ≤ z.length)
    (hlen_pal : ∀ i < m, IsPal (z.take (len i)))
    (hlen_lo : ∀ i < m, IsLowOrderPal (z.take (len i)))
    (hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1)) :
    let CB_z : Finset ℕ := ((treeLevel len m (m - 1)).map Prod.fst).toFinset
    ∀ a₀ b₀ ξ : ℕ, a₀ ≤ b₀ → b₀ < z.length → 0 < ξ →
      HasPeriod (listSlice z a₀ (b₀ + 1)) ξ →
      ∃ A : Finset ℕ, A.card ≤ 12 ∧
        CB_z.filter (fun x => a₀ ≤ x ∧ x ≤ b₀) ⊆ A.biUnion (fun a => Finset.Ico a (a + ξ)) := by
  intro CB_z a₀ b₀ ξ hab₀ hb₀ hξ hper
  by_cases hempty : (CB_z.filter (fun x => a₀ ≤ x ∧ x ≤ b₀)) = ∅
  · refine ⟨∅, by simp, ?_⟩
    rw [hempty]
    exact Finset.empty_subset _
  have hne : (CB_z.filter (fun x => a₀ ≤ x ∧ x ≤ b₀)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hempty
  rcases hne with ⟨x₀, hx₀⟩
  simp only [CB_z, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx₀
  rcases hx₀ with ⟨⟨⟨l₀, r₀⟩, hmem₀, rfl⟩, ha₀x, hxb₀⟩
  have hw₀ := treeLevel_width len m hlen_double (m - 1) (by omega) (l₀, r₀) hmem₀
  have hm_sub : m - 1 - (m - 1) = 0 := by omega
  rw [hm_sub, hlen0] at hw₀
  have hleaf_in : a₀ ≤ l₀ ∧ r₀ ≤ b₀ + 1 := by dsimp only at ha₀x hxb₀ hw₀ ⊢; omega
  let goodDepths : Finset ℕ :=
    (Finset.range m).filter (fun d => ∃ p ∈ treeLevel len m d, a₀ ≤ p.1 ∧ p.2 ≤ b₀ + 1)
  have hgood_ne : goodDepths.Nonempty :=
    ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨(l₀, r₀), hmem₀, hleaf_in⟩⟩⟩
  let d_min := goodDepths.min' hgood_ne
  have hd_min_mem : d_min ∈ goodDepths := Finset.min'_mem goodDepths hgood_ne
  have hd_min_le : ∀ d ∈ goodDepths, d_min ≤ d := fun d hd => Finset.min'_le goodDepths d hd
  simp only [goodDepths, Finset.mem_filter, Finset.mem_range] at hd_min_mem
  rcases hd_min_mem with ⟨hd_min_lt, p_star, hp_star_mem, hp_star_l, hp_star_r⟩
  have hstar_props := treeLevel_props z len m hm hlen_le hlen_pal hlen_double d_min hd_min_lt p_star hp_star_mem
  have hstar_pos : 1 ≤ len (m - 1 - d_min) := hlen_pos (m - 1 - d_min) (by omega)
  have hstar_len : (z.take (len (m - 1 - d_min))).length = len (m - 1 - d_min) := by
    rw [List.length_take]; exact Nat.min_eq_left (hlen_le (m - 1 - d_min) (by omega))
  have hstar_slice : z.take (len (m - 1 - d_min)) =
      listSlice (listSlice z a₀ (b₀ + 1)) (p_star.1 - a₀) (p_star.2 - a₀) := by
    rw [← hstar_props.2.2, listSlice_listSlice _ (by omega) (by omega)]
    congr 1 <;> omega
  have hstar_per : HasPeriod (z.take (len (m - 1 - d_min))) ξ := by
    rw [hstar_slice]
    exact hasPeriod_listSlice hper
  have hL_bound : len (m - 1 - d_min) < 3 * ξ := by
    have hlo := (hlen_lo (m - 1 - d_min) (by omega)).2.2 ξ hstar_per
    rwa [hstar_len] at hlo
  let hits : Finset ℕ :=
    (Finset.range (treeLevel len m d_min).length).filter (fun i =>
      if hi : i < (treeLevel len m d_min).length then
        let p := (treeLevel len m d_min)[i]'hi
        p.1 ≤ b₀ ∧ a₀ < p.2
      else False)
  have hhits_card : hits.card ≤ 4 := by
    by_contra hbig
    have hge5 : 5 ≤ hits.card := by omega
    have hhits_ne : hits.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ := hits.min' hhits_ne
    have hi₀_mem : i₀ ∈ hits := Finset.min'_mem hits hhits_ne
    have hi₀_le : ∀ i ∈ hits, i₀ ≤ i := fun i hi => Finset.min'_le hits i hi
    have hsub_range : hits ⊆ Finset.Ico i₀ (i₀ + 4) → False := by
      intro hsub
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    have hex_far : ∃ i₄ ∈ hits, i₀ + 4 ≤ i₄ := by
      by_contra hno
      push Not at hno
      apply hsub_range
      intro i hi
      exact Finset.mem_Ico.mpr ⟨hi₀_le i hi, by have := hno i hi; omega⟩
    rcases hex_far with ⟨i₄, hi₄_mem, hi₄_ge⟩
    have hi₀_lt_len : i₀ < (treeLevel len m d_min).length :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
    have hi₄_lt_len : i₄ < (treeLevel len m d_min).length :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi₄_mem).1
    have hi₀_hit : a₀ < ((treeLevel len m d_min)[i₀]'hi₀_lt_len).2 := by
      have h := (Finset.mem_filter.mp hi₀_mem).2
      rw [dif_pos hi₀_lt_len] at h
      exact h.2
    have hi₄_hit : ((treeLevel len m d_min)[i₄]'hi₄_lt_len).1 ≤ b₀ := by
      have h := (Finset.mem_filter.mp hi₄_mem).2
      rw [dif_pos hi₄_lt_len] at h
      exact h.1
    have hd_min_pos : 0 < d_min := by
      by_contra h0
      have : d_min = 0 := by omega
      rw [this, treeLevel_length, pow_zero] at hi₄_lt_len
      omega
    have hcont : ∀ t, i₀ < t → t < i₄ → ∀ (htlen : t < (treeLevel len m d_min).length),
        a₀ ≤ ((treeLevel len m d_min)[t]'htlen).1 ∧
        ((treeLevel len m d_min)[t]'htlen).2 ≤ b₀ + 1 := by
      intro t ht1 ht2 htlen
      have hdisj1 := treeLevel_disjoint len m hlen_double d_min hd_min_lt i₀ t ht1 htlen
      have hdisj2 := treeLevel_disjoint len m hlen_double d_min hd_min_lt t i₄ ht2 hi₄_lt_len
      omega
    obtain ⟨k, hk_lo, hk_hi⟩ : ∃ k, i₀ < 2 * k ∧ 2 * k + 1 < i₄ := by
      rcases Nat.even_or_odd (i₀ + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k, by omega, by omega⟩
      · refine ⟨k + 1, by omega, by omega⟩
    have hps := treeLevel_parent_sibling len m hlen_double d_min hd_min_pos hd_min_lt k (by omega)
    dsimp only at hps
    rcases hps with ⟨q, hq_mem, hq1, hq2⟩
    have hc1 := hcont (2 * k) hk_lo (by omega) (by omega)
    have hc2 := hcont (2 * k + 1) (by omega) hk_hi (by omega)
    have hq_good : d_min - 1 ∈ goodDepths := by
      simp only [goodDepths, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, q, hq_mem, by omega, by omega⟩
    have hle_min := hd_min_le (d_min - 1) hq_good
    omega
  let A : Finset ℕ := hits.biUnion (fun i =>
    if hi : i < (treeLevel len m d_min).length then
      let l := ((treeLevel len m d_min)[i]'hi).1
      {l, l + ξ, l + 2 * ξ}
    else ∅)
  refine ⟨A, ?_, ?_⟩
  · have hA_card : A.card ≤ ∑ i ∈ hits, 3 := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
      · simp
    simp only [Finset.sum_const, smul_eq_mul] at hA_card
    omega
  · intro x hx
    simp only [CB_z, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨⟨⟨l, r⟩, hmem_leaf, rfl⟩, hax, hxb⟩
    have hw_leaf := treeLevel_width len m hlen_double (m - 1) (by omega) (l, r) hmem_leaf
    rw [hm_sub, hlen0] at hw_leaf
    dsimp only at hax hxb hw_leaf ⊢
    rcases treeLevel_ancestor len m hlen_double d_min (m - 1) (by omega) (by omega) (l, r) hmem_leaf with
      ⟨q, hq_mem, hq1, hq2⟩
    rcases List.mem_iff_getElem.mp hq_mem with ⟨i, hi_len, hqi⟩
    have hi_hit : i ∈ hits := by
      simp only [hits, Finset.mem_filter, Finset.mem_range]
      refine ⟨hi_len, ?_⟩
      rw [dif_pos hi_len, hqi]
      omega
    have hq_width := treeLevel_width len m hlen_double d_min hd_min_lt q hq_mem
    have hq_lt_3 : q.2 - q.1 < 3 * ξ := by omega
    have hq_sub : q.1 ≤ l ∧ l < q.2 := by omega
    have hl_cov : l ∈ (if hi : i < (treeLevel len m d_min).length then
        let l' := ((treeLevel len m d_min)[i]'hi).1
        Finset.Ico l' (l' + ξ) ∪ Finset.Ico (l' + ξ) (l' + ξ + ξ) ∪ Finset.Ico (l' + 2 * ξ) (l' + 2 * ξ + ξ)
        else ∅) := by
      rw [dif_pos hi_len]
      have hq1_eq : ((treeLevel len m d_min)[i]'hi_len).1 = q.1 := by rw [hqi]
      rw [hq1_eq]
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    simp only [A, Finset.mem_biUnion, Finset.mem_Ico]
    by_cases hc1 : l < q.1 + ξ
    · refine ⟨q.1, ⟨i, hi_hit, ?_⟩, by omega, hc1⟩
      rw [dif_pos hi_len, hqi]; simp
    · by_cases hc2 : l < q.1 + 2 * ξ
      · refine ⟨q.1 + ξ, ⟨i, hi_hit, ?_⟩, by omega, by omega⟩
        rw [dif_pos hi_len, hqi]; simp
      · refine ⟨q.1 + 2 * ξ, ⟨i, hi_hit, ?_⟩, by omega, by omega⟩
        rw [dif_pos hi_len, hqi]; simp

/-- Nested periodic structure of degree `m` on `z'`, localized inside `[A, B]`. -/
def IsNPSIn {β : Type} (z' : List β) : ℕ → ℕ → ℕ → Finset ℕ → Prop
  | A, B, 0, D => (∀ x ∈ D, A ≤ x ∧ x ≤ B) ∧ D.card ≤ 1
  | A, B, m + 1, D =>
      (∀ x ∈ D, A ≤ x ∧ x ≤ B) ∧
      (D.Nonempty →
        ∃ (ξ L R L₀ R₀ : ℕ) (D₀ : Finset ℕ),
          0 < ξ ∧ A ≤ L ∧ L ≤ R ∧ R ≤ B ∧
          L ≤ L₀ ∧ L₀ ≤ R₀ ∧ R₀ ≤ R ∧ R₀ < L₀ + ξ ∧
          HasPeriod (listSlice z' L (R + 1)) ξ ∧
          (∀ x ∈ D, L ≤ x ∧ x ≤ R) ∧
          IsNPSIn z' L₀ R₀ m D₀ ∧
          (∀ x ∈ D, ∃ y ∈ D₀, x % ξ = y % ξ))

/-- Nested periodic structure of degree `m` on `z'`. -/
def IsNPS {β : Type} (z' : List β) (m : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.range z'.length ∧ IsNPSIn z' 0 (z'.length - 1) m D

lemma hasPeriod_reverse {β : Type} {w : List β} {p : ℕ} (hp : HasPeriod w p) :
    HasPeriod w.reverse p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse (by simp; omega), List.getElem_reverse (by simp; omega)]
  have h1 := hp.2 (w.length - 1 - (i + p)) (by omega)
  exact (list_getElem_congr (by omega) (by omega) (by omega)).trans h1.symm

lemma listSlice_reverse_of_pal {β : Type} {z' : List β} {A B L R : ℕ}
    (hpal : IsPal (listSlice z' A (B + 1))) (hAL : A ≤ L) (hLR : L ≤ R)
    (hRB : R ≤ B) (hBz : B < z'.length) :
    listSlice z' (A + B - R) (A + B - L + 1) = (listSlice z' L (R + 1)).reverse := by
  apply List.ext_getElem
  · rw [listSlice_length _ (by omega) (by omega), List.length_reverse,
      listSlice_length _ (by omega) (by omega)]
    omega
  · intro k hk1 hk2
    rw [listSlice_length _ (by omega) (by omega)] at hk1
    have hk_rev : k < (listSlice z' L (R + 1)).reverse.length := by
      rw [List.length_reverse, listSlice_length _ (by omega) (by omega)]
      omega
    have hlen_LR : (listSlice z' L (R + 1)).length = R + 1 - L :=
      listSlice_length _ (by omega) (by omega)
    have hidx0 : (listSlice z' L (R + 1)).length - 1 - k < (listSlice z' L (R + 1)).length := by omega
    have h0 : (listSlice z' L (R + 1)).reverse[k]'hk_rev =
        (listSlice z' L (R + 1))[(listSlice z' L (R + 1)).length - 1 - k]'hidx0 :=
      List.getElem_reverse hk_rev
    have h0' : (listSlice z' L (R + 1))[(listSlice z' L (R + 1)).length - 1 - k]'hidx0 =
        (listSlice z' L (R + 1))[R - L - k]'(by rw [hlen_LR]; omega) :=
      list_getElem_congr hidx0 (by rw [hlen_LR]; omega) (by rw [hlen_LR]; omega)
    rw [listSlice_getElem _ (by rw [listSlice_length _ (by omega) (by omega)]; exact hk1) (by omega)]
    rw [h0, h0']
    rw [listSlice_getElem _ (by rw [hlen_LR]; omega) (by omega)]
    have hAB_len : (listSlice z' A (B + 1)).length = B + 1 - A :=
      listSlice_length _ (by omega) (by omega)
    have hidx1 : R - k - A < (listSlice z' A (B + 1)).length := by rw [hAB_len]; omega
    have hidx2 : B - R + k < (listSlice z' A (B + 1)).length := by rw [hAB_len]; omega
    have h1 : z'[L + (R - L - k)]'(by omega) = (listSlice z' A (B + 1))[R - k - A]'hidx1 := by
      rw [listSlice_getElem _ hidx1 (by omega)]
      exact list_getElem_congr (by omega) (by omega) (by omega)
    have h2 : (listSlice z' A (B + 1))[R - k - A]'hidx1 =
        (listSlice z' A (B + 1))[B - R + k]'hidx2 := by
      have hp := pal_getElem hpal hidx1
      exact hp.trans (list_getElem_congr (by omega) hidx2 (by rw [hAB_len]; omega))
    have h3 : (listSlice z' A (B + 1))[B - R + k]'hidx2 = z'[A + B - R + k]'(by omega) := by
      rw [listSlice_getElem _ hidx2 (by omega)]
      exact list_getElem_congr (by omega) (by omega) (by omega)
    exact (h1.trans (h2.trans h3)).symm

lemma nat_sub_add_mod_eq {x y A B ξ : ℕ} (hAx : A ≤ x) (hAy : A ≤ y) (hmod : x % ξ = y % ξ) :
    (x - A + B) % ξ = (y - A + B) % ξ := by
  have h1 : x - A + A ≡ y - A + A [MOD ξ] := by
    simpa [Nat.ModEq, Nat.sub_add_cancel hAx, Nat.sub_add_cancel hAy] using hmod
  exact ((Nat.ModEq.add_right_cancel' A h1).add_right B)

lemma nat_sub_mod_eq {x y M ξ : ℕ} (hxM : x ≤ M) (hyM : y ≤ M) (hmod : x % ξ = y % ξ) :
    (M - x) % ξ = (M - y) % ξ := by
  have h1 : M - x + y ≡ M - y + y [MOD ξ] := by
    have hxy : M - x + x = M - y + y := by omega
    have hmod' : (x : ℕ) ≡ y [MOD ξ] := hmod
    calc M - x + y ≡ M - x + x [MOD ξ] := Nat.ModEq.add_left (M - x) hmod'.symm
      _ = M - y + y := hxy
  exact Nat.ModEq.add_right_cancel' y h1

lemma listSlice_eq_of_period {β : Type} {z' : List β} {L R ξ a₁ a₂ len : ℕ}
    (hper : HasPeriod (listSlice z' L (R + 1)) ξ) (hRz : R < z'.length)
    (hL1 : L ≤ a₁) (h1R : a₁ + len ≤ R + 1)
    (hL2 : L ≤ a₂) (h2R : a₂ + len ≤ R + 1)
    (hmod : a₁ % ξ = a₂ % ξ) :
    listSlice z' a₁ (a₁ + len) = listSlice z' a₂ (a₂ + len) := by
  apply List.ext_getElem
  · rw [listSlice_length _ (by omega) (by omega), listSlice_length _ (by omega) (by omega)]
    omega
  · intro k hk1 hk2
    rw [listSlice_length _ (by omega) (by omega)] at hk1
    rw [listSlice_getElem _ (by rw [listSlice_length _ (by omega) (by omega)]; exact hk1) (by omega),
      listSlice_getElem _ (by rw [listSlice_length _ (by omega) (by omega)]; omega) (by omega)]
    have hlenW : (listSlice z' L (R + 1)).length = R + 1 - L :=
      listSlice_length _ (by omega) (by omega)
    have hidx1 : a₁ - L + k < (listSlice z' L (R + 1)).length := by rw [hlenW]; omega
    have hidx2 : a₂ - L + k < (listSlice z' L (R + 1)).length := by rw [hlenW]; omega
    have hmod_k : (a₁ - L + k) % ξ = (a₂ - L + k) % ξ := nat_sub_add_mod_eq hL1 hL2 hmod
    have hget := hasPeriod_eq_of_mod hper hidx1 hidx2 hmod_k
    rw [listSlice_getElem _ hidx1 (by omega), listSlice_getElem _ hidx2 (by omega)] at hget
    exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
      (hget.trans (list_getElem_congr (by omega) (by omega) (by omega)))

lemma three_shift_of_mod {ξ a x b y : ℕ} (hξ : 0 < ξ)
    (hax1 : a ≤ x) (hax2 : x < a + ξ) (hby1 : b ≤ y) (hby2 : y < b + ξ)
    (hmod : x % ξ = y % ξ) :
    x + (b / ξ) * ξ = y + (a / ξ) * ξ ∨
    x + (b / ξ + 1) * ξ = y + (a / ξ) * ξ ∨
    x + (b / ξ) * ξ = y + (a / ξ + 1) * ξ := by
  have hxq : x / ξ = a / ξ ∨ x / ξ = a / ξ + 1 := by
    have hlo : a / ξ ≤ x / ξ := Nat.div_le_div_right hax1
    have hhi : x / ξ ≤ (a + ξ) / ξ := Nat.div_le_div_right hax2.le
    have hsucc : (a + ξ) / ξ = a / ξ + 1 := Nat.add_div_right a hξ
    omega
  have hyq : y / ξ = b / ξ ∨ y / ξ = b / ξ + 1 := by
    have hlo : b / ξ ≤ y / ξ := Nat.div_le_div_right hby1
    have hhi : y / ξ ≤ (b + ξ) / ξ := Nat.div_le_div_right hby2.le
    have hsucc : (b + ξ) / ξ = b / ξ + 1 := Nat.add_div_right b hξ
    omega
  have hdx := Nat.div_add_mod x ξ
  have hdy := Nat.div_add_mod y ξ
  rcases hxq with hx0 | hx1 <;> rcases hyq with hy0 | hy1
  · left; nlinarith
  · right; left; nlinarith
  · right; right; nlinarith
  · left; nlinarith

lemma isNPSIn_empty {β : Type} (z' : List β) (A B m : ℕ) : IsNPSIn z' A B m ∅ := by
  cases m with
  | zero => simp [IsNPSIn]
  | succ m => simp [IsNPSIn]

lemma isNPSIn_widen {β : Type} {z' : List β} {A A' B B' m : ℕ} {D : Finset ℕ}
    (hAA' : A' ≤ A) (hBB' : B ≤ B') (hD : IsNPSIn z' A B m D) :
    IsNPSIn z' A' B' m D := by
  cases m with
  | zero =>
    refine ⟨fun x hx => ?_, hD.2⟩
    have := hD.1 x hx
    omega
  | succ m =>
    refine ⟨fun x hx => ?_, fun hne => ?_⟩
    · have := hD.1 x hx
      omega
    · rcases hD.2 hne with ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
        hper, hD_LR, hD0, hmod⟩
      exact ⟨ξ, L, R, L₀, R₀, D₀, hξ, by omega, hLR, by omega, hLL0, hL0R0, hR0R, hR0_xi,
        hper, hD_LR, hD0, hmod⟩

lemma isNPSIn_subset {β : Type} {z' : List β} {A B m : ℕ} {D D' : Finset ℕ}
    (hsub : D' ⊆ D) (hD : IsNPSIn z' A B m D) : IsNPSIn z' A B m D' := by
  cases m with
  | zero =>
    exact ⟨fun x hx => hD.1 x (hsub hx), (Finset.card_le_card hsub).trans hD.2⟩
  | succ m =>
    refine ⟨fun x hx => hD.1 x (hsub hx), fun hne => ?_⟩
    rcases hne with ⟨x₀, hx₀⟩
    rcases hD.2 ⟨x₀, hsub hx₀⟩ with ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
      hper, hD_LR, hD0, hmod⟩
    exact ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
      hper, fun x hx => hD_LR x (hsub hx), hD0, fun x hx => hmod x (hsub hx)⟩

lemma isNPSIn_succ {β : Type} {z' : List β} {A B m : ℕ} {D : Finset ℕ}
    (hAB : A ≤ B) (hD : IsNPSIn z' A B m D) : IsNPSIn z' A B (m + 1) D := by
  refine ⟨fun x hx => ?_, fun _hne => ?_⟩
  · cases m with
    | zero => exact hD.1 x hx
    | succ m => exact hD.1 x hx
  · refine ⟨B - A + 1, A, B, A, B, D, by omega, le_rfl, hAB, le_rfl, le_rfl, hAB, le_rfl,
      by omega, ?_, ?_, hD, fun x hx => ⟨x, hx, rfl⟩⟩
    · refine ⟨by omega, fun i hi => ?_⟩
      have hlen_le : (listSlice z' A (B + 1)).length ≤ B + 1 - A :=
        List.length_take_le (B + 1 - A) (z'.drop A)
      omega
    · intro x hx
      cases m with
      | zero => exact hD.1 x hx
      | succ m => exact hD.1 x hx

lemma isNPSIn_translate {β : Type} {z' : List β} :
    ∀ m A₁ B₁ A₂ B₂ (D : Finset ℕ),
      A₁ ≤ B₁ → B₁ < z'.length → A₂ ≤ B₂ → B₂ < z'.length →
      B₁ - A₁ = B₂ - A₂ →
      listSlice z' A₁ (B₁ + 1) = listSlice z' A₂ (B₂ + 1) →
      IsNPSIn z' A₁ B₁ m D →
      IsNPSIn z' A₂ B₂ m (D.image (fun x => x - A₁ + A₂)) := by
  intro m
  induction m with
  | zero =>
    intro A₁ B₁ A₂ B₂ D hAB1 _ hAB2 _ hlen _ hD
    refine ⟨?_, (Finset.card_image_le).trans hD.2⟩
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    have hx_b := hD.1 x hx
    omega
  | succ m ih =>
    intro A₁ B₁ A₂ B₂ D hAB1 hB1z hAB2 hB2z hlen hslice hD
    refine ⟨?_, fun hne => ?_⟩
    · intro x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      have hx_b := hD.1 x hx
      omega
    · rcases Finset.image_nonempty.mp hne with hD_ne
      rcases hD.2 hD_ne with ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
        hper, hD_LR, hD0, hmod⟩
      let L' := L - A₁ + A₂
      let R' := R - A₁ + A₂
      let L₀' := L₀ - A₁ + A₂
      let R₀' := R₀ - A₁ + A₂
      let D₀' := D₀.image (fun x => x - A₁ + A₂)
      have hslice_LR : listSlice z' L (R + 1) = listSlice z' L' (R' + 1) := by
        have h1 : listSlice z' L (R + 1) =
            listSlice (listSlice z' A₁ (B₁ + 1)) (L - A₁) (R + 1 - A₁) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        have h2 : listSlice z' L' (R' + 1) =
            listSlice (listSlice z' A₂ (B₂ + 1)) (L - A₁) (R + 1 - A₁) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        rw [h1, hslice, ← h2]
      have hslice_L0R0 : listSlice z' L₀ (R₀ + 1) = listSlice z' L₀' (R₀' + 1) := by
        have h1 : listSlice z' L₀ (R₀ + 1) =
            listSlice (listSlice z' A₁ (B₁ + 1)) (L₀ - A₁) (R₀ + 1 - A₁) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        have h2 : listSlice z' L₀' (R₀' + 1) =
            listSlice (listSlice z' A₂ (B₂ + 1)) (L₀ - A₁) (R₀ + 1 - A₁) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        rw [h1, hslice, ← h2]
      have hih := ih L₀ R₀ L₀' R₀' D₀ hL0R0 (by omega) (by omega) (by omega) (by omega) hslice_L0R0 hD0
      have hD0_eq : D₀.image (fun x => x - L₀ + L₀') = D₀' := by
        ext z
        simp only [D₀', Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxb : L₀ ≤ x ∧ x ≤ R₀ := by
            cases m with
            | zero => exact hD0.1 x hx
            | succ m => exact hD0.1 x hx
          exact ⟨x, hx, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          have hxb : L₀ ≤ x ∧ x ≤ R₀ := by
            cases m with
            | zero => exact hD0.1 x hx
            | succ m => exact hD0.1 x hx
          exact ⟨x, hx, by omega⟩
      rw [hD0_eq] at hih
      refine ⟨ξ, L', R', L₀', R₀', D₀', hξ, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ?_, ?_, hih, ?_⟩
      · rwa [← hslice_LR]
      · intro x' hx'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        have := hD_LR x hx
        omega
      · intro x' hx'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases hmod x hx with ⟨y, hy, hxy⟩
        have hx_b := hD.1 x hx
        have hy_b : L₀ ≤ y ∧ y ≤ R₀ := by
          cases m with
          | zero => exact hD0.1 y hy
          | succ m => exact hD0.1 y hy
        exact ⟨y - A₁ + A₂, Finset.mem_image_of_mem _ hy,
          nat_sub_add_mod_eq hx_b.1 (by omega) hxy⟩

lemma isNPSIn_reverse {β : Type} {z' : List β} :
    ∀ m A₁ B₁ A₂ B₂ (D : Finset ℕ),
      A₁ ≤ B₁ → B₁ < z'.length → A₂ ≤ B₂ → B₂ < z'.length →
      B₁ - A₁ = B₂ - A₂ →
      listSlice z' A₂ (B₂ + 1) = (listSlice z' A₁ (B₁ + 1)).reverse →
      IsNPSIn z' A₁ B₁ m D →
      IsNPSIn z' A₂ B₂ m (D.image (fun x => A₂ + B₁ - x)) := by
  intro m
  induction m with
  | zero =>
    intro A₁ B₁ A₂ B₂ D hAB1 _ hAB2 _ hlen _ hD
    refine ⟨?_, (Finset.card_image_le).trans hD.2⟩
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    have hx_b := hD.1 x hx
    omega
  | succ m ih =>
    intro A₁ B₁ A₂ B₂ D hAB1 hB1z hAB2 hB2z hlen hrev hD
    refine ⟨?_, fun hne => ?_⟩
    · intro x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      have hx_b := hD.1 x hx
      omega
    · rcases Finset.image_nonempty.mp hne with hD_ne
      rcases hD.2 hD_ne with ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
        hper, hD_LR, hD0, hmod⟩
      let L' := A₂ + B₁ - R
      let R' := A₂ + B₁ - L
      let L₀' := A₂ + B₁ - R₀
      let R₀' := A₂ + B₁ - L₀
      let D₀' := D₀.image (fun x => A₂ + B₁ - x)
      have hrev_sub : ∀ C D', A₁ ≤ C → C ≤ D' → D' ≤ B₁ →
          listSlice z' (A₂ + B₁ - D') (A₂ + B₁ - C + 1) = (listSlice z' C (D' + 1)).reverse := by
        intro C D' hAC hCD hDB
        have hslice_rev_sub : listSlice z' (A₂ + B₁ - D') (A₂ + B₁ - C + 1) =
            listSlice (listSlice z' A₂ (B₂ + 1)) (B₁ - D') (B₁ - C + 1) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        rw [hslice_rev_sub, hrev]
        apply List.ext_getElem
        · rw [listSlice_length _ (by omega) (by rw [List.length_reverse, listSlice_length _ (by omega) (by omega)]; omega),
            List.length_reverse, listSlice_length _ (by omega) (by omega)]
          omega
        · intro k hk1 hk2
          have hlen1 : (listSlice (listSlice z' A₁ (B₁ + 1)).reverse (B₁ - D') (B₁ - C + 1)).length =
              D' + 1 - C := by
            rw [listSlice_length _ (by omega) (by rw [List.length_reverse, listSlice_length _ (by omega) (by omega)]; omega)]
            omega
          have hlen_rev : (listSlice z' A₁ (B₁ + 1)).reverse.length = B₁ + 1 - A₁ := by
            rw [List.length_reverse, listSlice_length _ (by omega) (by omega)]
          have hlen_orig : (listSlice z' A₁ (B₁ + 1)).length = B₁ + 1 - A₁ :=
            listSlice_length _ (by omega) (by omega)
          have hlen_sub : (listSlice z' C (D' + 1)).length = D' + 1 - C :=
            listSlice_length _ (by omega) (by omega)
          have hidx_rev : B₁ - D' + k < (listSlice z' A₁ (B₁ + 1)).reverse.length := by
            rw [hlen_rev]; rw [hlen1] at hk1; omega
          have hidx_sub_rev : k < (listSlice z' C (D' + 1)).reverse.length := by
            rw [List.length_reverse, hlen_sub]; rw [hlen1] at hk1; omega
          have hget1 : (listSlice (listSlice z' A₁ (B₁ + 1)).reverse (B₁ - D') (B₁ - C + 1))[k]'hk1 =
              (listSlice z' A₁ (B₁ + 1)).reverse[B₁ - D' + k]'hidx_rev :=
            listSlice_getElem _ hk1 hidx_rev
          have hget2 : (listSlice z' A₁ (B₁ + 1)).reverse[B₁ - D' + k]'hidx_rev =
              (listSlice z' A₁ (B₁ + 1))[(listSlice z' A₁ (B₁ + 1)).length - 1 - (B₁ - D' + k)]'(by omega) :=
            List.getElem_reverse hidx_rev
          have hget3 : (listSlice z' A₁ (B₁ + 1))[(listSlice z' A₁ (B₁ + 1)).length - 1 - (B₁ - D' + k)]'(by omega) =
              z'[A₁ + (B₁ - A₁ - (B₁ - D' + k))]'(by omega) := by
            rw [listSlice_getElem _ (by omega) (by omega)]
            exact list_getElem_congr (by omega) (by omega) (by omega)
          have hget4 : (listSlice z' C (D' + 1)).reverse[k]'hk2 =
              (listSlice z' C (D' + 1))[(listSlice z' C (D' + 1)).length - 1 - k]'(by rw [List.length_reverse] at hk2; omega) :=
            List.getElem_reverse hk2
          have hget5 : (listSlice z' C (D' + 1))[(listSlice z' C (D' + 1)).length - 1 - k]'(by rw [List.length_reverse] at hk2; omega) =
              z'[C + (D' - C - k)]'(by omega) := by
            rw [listSlice_getElem _ (by omega) (by omega)]
            exact list_getElem_congr (by omega) (by omega) (by rw [hlen_sub]; omega)
          rw [hget1, hget2, hget3, hget4, hget5]
          exact list_getElem_congr (by omega) (by omega) (by rw [hlen1] at hk1; omega)
      have hrev_LR : listSlice z' L' (R' + 1) = (listSlice z' L (R + 1)).reverse :=
        hrev_sub L R hAL hLR hRB
      have hrev_L0R0 : listSlice z' L₀' (R₀' + 1) = (listSlice z' L₀ (R₀ + 1)).reverse :=
        hrev_sub L₀ R₀ (by omega) hL0R0 (by omega)
      have hih := ih L₀ R₀ L₀' R₀' D₀ hL0R0 (by omega) (by omega) (by omega) (by omega) hrev_L0R0 hD0
      have hD0_eq : D₀.image (fun x => L₀' + R₀ - x) = D₀' := by
        ext z
        simp only [D₀', Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxb : L₀ ≤ x ∧ x ≤ R₀ := by
            cases m with
            | zero => exact hD0.1 x hx
            | succ m => exact hD0.1 x hx
          exact ⟨x, hx, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          have hxb : L₀ ≤ x ∧ x ≤ R₀ := by
            cases m with
            | zero => exact hD0.1 x hx
            | succ m => exact hD0.1 x hx
          exact ⟨x, hx, by omega⟩
      rw [hD0_eq] at hih
      refine ⟨ξ, L', R', L₀', R₀', D₀', hξ, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ?_, ?_, hih, ?_⟩
      · rw [hrev_LR]; exact hasPeriod_reverse hper
      · intro x' hx'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        have := hD_LR x hx
        omega
      · intro x' hx'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases hmod x hx with ⟨y, hy, hxy⟩
        have hx_b := hD.1 x hx
        have hy_b : L₀ ≤ y ∧ y ≤ R₀ := by
          cases m with
          | zero => exact hD0.1 y hy
          | succ m => exact hD0.1 y hy
        exact ⟨A₂ + B₁ - y, Finset.mem_image_of_mem _ hy,
          nat_sub_mod_eq (by omega) (by omega) hxy⟩

lemma shift_cover_window {β : Type} {z' : List β} {m : ℕ}
    (ih_m : ∀ A B A' B' (D : Finset ℕ),
      A ≤ A' → A' ≤ B' → B' ≤ B → B < z'.length →
      IsNPSIn z' A B m D → (∀ x ∈ D, A' ≤ x ∧ x ≤ B') →
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
        (∀ E ∈ F, IsNPSIn z' A' B' m E) ∧ D ⊆ F.biUnion id)
    {ξ L R L₀ R₀ a b : ℕ} {D₀ S : Finset ℕ}
    (hξ : 0 < ξ) (hLL0 : L ≤ L₀) (_hL0R0 : L₀ ≤ R₀) (hR0R : R₀ ≤ R) (hRz : R < z'.length)
    (hR0_xi : R₀ < L₀ + ξ)
    (hper : HasPeriod (listSlice z' L (R + 1)) ξ)
    (hD0 : IsNPSIn z' L₀ R₀ m D₀)
    (hLa : L ≤ a) (_hab : a ≤ b) (hbR : b ≤ R) (hb_xi : b < a + ξ)
    (hS_sub : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hS_mod : ∀ x ∈ S, ∃ y ∈ D₀, x % ξ = y % ξ) :
    ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) ∧
      (∀ E ∈ F, IsNPSIn z' a b m E) ∧ S ⊆ F.biUnion id := by
  have piece_cover : ∀ c₁ c₂ : ℕ,
      let S_c := S.filter (fun x => ∃ y ∈ D₀, x + c₁ * ξ = y + c₂ * ξ)
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
        (∀ E ∈ F, IsNPSIn z' a b m E) ∧ S_c ⊆ F.biUnion id := by
    intro c₁ c₂ S_c
    let D₀_c := D₀.filter (fun y => ∃ x ∈ S_c, x + c₁ * ξ = y + c₂ * ξ)
    by_cases hne : D₀_c.Nonempty
    · let u := D₀_c.min' hne
      let v := D₀_c.max' hne
      have hu_mem : u ∈ D₀_c := Finset.min'_mem D₀_c hne
      have hv_mem : v ∈ D₀_c := Finset.max'_mem D₀_c hne
      have huv : u ≤ v := Finset.min'_le D₀_c v hv_mem
      have hu_b : L₀ ≤ u ∧ u ≤ R₀ := by
        have := Finset.mem_filter.mp hu_mem
        cases m with
        | zero => exact hD0.1 u this.1
        | succ m => exact hD0.1 u this.1
      have hv_b : L₀ ≤ v ∧ v ≤ R₀ := by
        have := Finset.mem_filter.mp hv_mem
        cases m with
        | zero => exact hD0.1 v this.1
        | succ m => exact hD0.1 v this.1
      rcases (Finset.mem_filter.mp hu_mem).2 with ⟨x_u, hx_u, hxu_eq⟩
      rcases (Finset.mem_filter.mp hv_mem).2 with ⟨x_v, hx_v, hxv_eq⟩
      have hx_u_b := hS_sub x_u (Finset.mem_filter.mp hx_u).1
      have hx_v_b := hS_sub x_v (Finset.mem_filter.mp hx_v).1
      let u' := x_u
      let v' := x_v
      have huv' : u' ≤ v' := by omega
      have hlen_uv : v - u = v' - u' := by omega
      have hmod_u : u % ξ = u' % ξ := by
        have h1 : (u + c₂ * ξ) % ξ = (u' + c₁ * ξ) % ξ := by rw [hxu_eq]
        simpa [Nat.add_mul_mod_self_right] using h1
      have hslice_uv : listSlice z' u (v + 1) = listSlice z' u' (v' + 1) := by
        have h1 : v + 1 = u + (v - u + 1) := by omega
        have h2 : v' + 1 = u' + (v - u + 1) := by omega
        rw [h1, h2]
        exact listSlice_eq_of_period hper hRz (by omega) (by omega) (by omega) (by omega) hmod_u
      have hD0c_nps : IsNPSIn z' L₀ R₀ m D₀_c := isNPSIn_subset (Finset.filter_subset _ _) hD0
      have hD0c_uv : ∀ y ∈ D₀_c, u ≤ y ∧ y ≤ v := fun y hy =>
        ⟨Finset.min'_le D₀_c y hy, Finset.le_max' D₀_c y hy⟩
      rcases ih_m L₀ R₀ u v D₀_c hu_b.1 huv hv_b.2 (by omega) hD0c_nps hD0c_uv with
        ⟨F₀, hF₀_card, hF₀_nps, hF₀_sub⟩
      let F := F₀.image (fun E => E.image (fun y => y - u + u'))
      refine ⟨F, Finset.card_image_le.trans hF₀_card, ?_, ?_⟩
      · intro E' hE'
        rcases Finset.mem_image.mp hE' with ⟨E, hEF, rfl⟩
        have htr := isNPSIn_translate m u v u' v' E huv (by omega) huv' (by omega) hlen_uv hslice_uv
          (hF₀_nps E hEF)
        exact isNPSIn_widen hx_u_b.1 hx_v_b.2 htr
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨y, hyD0, hxy_eq⟩
        have hy_c : y ∈ D₀_c := Finset.mem_filter.mpr ⟨hyD0, x, hx, hxy_eq⟩
        rcases Finset.mem_biUnion.mp (hF₀_sub hy_c) with ⟨E, hEF, hyE⟩
        refine Finset.mem_biUnion.mpr ⟨E.image (fun t => t - u + u'),
          Finset.mem_image_of_mem _ hEF, Finset.mem_image.mpr ⟨y, hyE, ?_⟩⟩
        have hy_ge : u ≤ y := Finset.min'_le D₀_c y hy_c
        omega
    · refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
      exfalso
      rcases (Finset.mem_filter.mp hx).2 with ⟨y, hyD0, hxy_eq⟩
      exact hne ⟨y, Finset.mem_filter.mpr ⟨hyD0, x, hx, hxy_eq⟩⟩
  rcases piece_cover (L₀ / ξ) (a / ξ) with ⟨F1, hF1_card, hF1_nps, hF1_sub⟩
  rcases piece_cover (L₀ / ξ + 1) (a / ξ) with ⟨F2, hF2_card, hF2_nps, hF2_sub⟩
  rcases piece_cover (L₀ / ξ) (a / ξ + 1) with ⟨F3, hF3_card, hF3_nps, hF3_sub⟩
  refine ⟨F1 ∪ F2 ∪ F3, ?_, ?_, ?_⟩
  · have h12 : (F1 ∪ F2).card ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    have h123 : (F1 ∪ F2 ∪ F3).card ≤ (F1 ∪ F2).card + F3.card := Finset.card_union_le _ F3
    rw [Nat.pow_succ]
    omega
  · intro E hE
    simp only [Finset.mem_union] at hE
    rcases hE with (hE | hE) | hE
    · exact hF1_nps E hE
    · exact hF2_nps E hE
    · exact hF3_nps E hE
  · intro x hx
    rcases hS_mod x hx with ⟨y, hyD0, hxy_mod⟩
    have hx_b := hS_sub x hx
    have hy_b : L₀ ≤ y ∧ y ≤ R₀ := by
      cases m with
      | zero => exact hD0.1 y hyD0
      | succ m => exact hD0.1 y hyD0
    rcases three_shift_of_mod hξ hx_b.1 (by omega) hy_b.1 (by omega) hxy_mod with h1 | h2 | h3
    · have hx1 : x ∈ S.filter (fun t => ∃ y ∈ D₀, t + (L₀ / ξ) * ξ = y + (a / ξ) * ξ) :=
        Finset.mem_filter.mpr ⟨hx, y, hyD0, h1⟩
      rcases Finset.mem_biUnion.mp (hF1_sub hx1) with ⟨E, hEF, hxE⟩
      exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_union_left _ (Finset.mem_union_left _ hEF), hxE⟩
    · have hx2 : x ∈ S.filter (fun t => ∃ y ∈ D₀, t + (L₀ / ξ + 1) * ξ = y + (a / ξ) * ξ) :=
        Finset.mem_filter.mpr ⟨hx, y, hyD0, h2⟩
      rcases Finset.mem_biUnion.mp (hF2_sub hx2) with ⟨E, hEF, hxE⟩
      exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_union_left _ (Finset.mem_union_right _ hEF), hxE⟩
    · have hx3 : x ∈ S.filter (fun t => ∃ y ∈ D₀, t + (L₀ / ξ) * ξ = y + (a / ξ + 1) * ξ) :=
        Finset.mem_filter.mpr ⟨hx, y, hyD0, h3⟩
      rcases Finset.mem_biUnion.mp (hF3_sub hx3) with ⟨E, hEF, hxE⟩
      exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_union_right _ hEF, hxE⟩

lemma isNPSIn_localize {β : Type} {z' : List β} :
    ∀ m A B A' B' (D : Finset ℕ),
      A ≤ A' → A' ≤ B' → B' ≤ B → B < z'.length →
      IsNPSIn z' A B m D →
      (∀ x ∈ D, A' ≤ x ∧ x ≤ B') →
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
        (∀ E ∈ F, IsNPSIn z' A' B' m E) ∧ D ⊆ F.biUnion id := by
  intro m
  induction m with
  | zero =>
    intro A B A' B' D _ _ _ _ hD hD_in
    refine ⟨{D}, by simp, ?_, ?_⟩
    · intro E hE
      simp only [Finset.mem_singleton] at hE
      subst hE
      exact ⟨hD_in, hD.2⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨D, Finset.mem_singleton_self D, hx⟩
  | succ m ih =>
    intro A B A' B' D hAA' hA'B' hB'B hBz hD hD_in
    by_cases hne : D.Nonempty
    · rcases hD.2 hne with ⟨ξ, L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi,
        hper, hD_LR, hD0, hmod⟩
      let L' := D.min' hne
      let R' := D.max' hne
      have hL'_mem : L' ∈ D := Finset.min'_mem D hne
      have hR'_mem : R' ∈ D := Finset.max'_mem D hne
      have hL'R' : L' ≤ R' := Finset.min'_le D R' hR'_mem
      have hL'_b := hD_LR L' hL'_mem
      have hR'_b := hD_LR R' hR'_mem
      have hL'_in := hD_in L' hL'_mem
      have hR'_in := hD_in R' hR'_mem
      by_cases hshort : R' < L' + ξ
      · rcases shift_cover_window ih hξ hLL0 hL0R0 hR0R (by omega) hR0_xi hper hD0
          hL'_b.1 hL'R' hR'_b.2 hshort (fun x hx => ⟨Finset.min'_le D x hx, Finset.le_max' D x hx⟩)
          hmod with ⟨F, hF_card, hF_nps, hF_sub⟩
        refine ⟨F.image (fun E => E), ?_, ?_, ?_⟩
        · simpa using hF_card
        · intro E hE
          simp only [Finset.image_id'] at hE
          exact isNPSIn_succ hA'B' (isNPSIn_widen hL'_in.1 hR'_in.2 (hF_nps E hE))
        · intro x hx
          rcases Finset.mem_biUnion.mp (hF_sub hx) with ⟨E, hEF, hxE⟩
          exact Finset.mem_biUnion.mpr ⟨E, by simpa using hEF, hxE⟩
      · have hlong : L' + ξ ≤ R' := Nat.le_of_not_lt hshort
        let b₀ := L' + ξ - 1
        let S := (Finset.Icc L' b₀).filter (fun x => ∃ y ∈ D₀, x % ξ = y % ξ)
        have hb₀_ge : L' ≤ b₀ := by omega
        have hb₀_le : b₀ ≤ R' := by omega
        have hS_sub : ∀ x ∈ S, L' ≤ x ∧ x ≤ b₀ := fun x hx =>
          Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        have hS_mod : ∀ x ∈ S, ∃ y ∈ D₀, x % ξ = y % ξ := fun x hx =>
          (Finset.mem_filter.mp hx).2
        rcases shift_cover_window ih hξ hLL0 hL0R0 hR0R (by omega) hR0_xi hper hD0
          hL'_b.1 hb₀_ge (by omega) (by omega) hS_sub hS_mod with ⟨G_set, hG_card, hG_nps, hG_sub⟩
        let f : Finset ℕ → Finset ℕ := fun G => D.filter (fun x => ∃ y ∈ G, x % ξ = y % ξ)
        refine ⟨G_set.image f, Finset.card_image_le.trans hG_card, ?_, ?_⟩
        · intro E hE
          rcases Finset.mem_image.mp hE with ⟨G, hGG, rfl⟩
          refine ⟨fun x hx => hD_in x (Finset.mem_filter.mp hx).1, fun hEne => ?_⟩
          have hper' : HasPeriod (listSlice z' L' (R' + 1)) ξ := by
            have hslice_eq : listSlice z' L' (R' + 1) =
                listSlice (listSlice z' L (R + 1)) (L' - L) (R' + 1 - L) := by
              rw [listSlice_listSlice _ (by omega) (by omega)]
              congr 1 <;> omega
            rw [hslice_eq]
            exact hasPeriod_listSlice hper
          refine ⟨ξ, L', R', L', b₀, G, hξ, hL'_in.1, hL'R', hR'_in.2, le_rfl, hb₀_ge, hb₀_le,
            by omega, hper', ?_, hG_nps G hGG, ?_⟩
          · intro x hx
            have hxD := (Finset.mem_filter.mp hx).1
            exact ⟨Finset.min'_le D x hxD, Finset.le_max' D x hxD⟩
          · intro x hx
            exact (Finset.mem_filter.mp hx).2
        · intro x hx
          rcases hmod x hx with ⟨y, hyD0, hxy_mod⟩
          have hx_ge : L' ≤ x := Finset.min'_le D x hx
          let r := L' + (x - L') % ξ
          have hr_mem : r ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, y, hyD0, ?_⟩
            · have := Nat.mod_lt (x - L') hξ
              omega
            · have hr_mod : r % ξ = x % ξ := by
                have hadd : r + 0 ≡ x + 0 [MOD ξ] := by
                  have hx_eq : x = L' + ξ * ((x - L') / ξ) + (x - L') % ξ := by
                    have hdm := Nat.div_add_mod (x - L') ξ
                    omega
                  calc r = L' + (x - L') % ξ := rfl
                    _ ≡ L' + (x - L') % ξ + ξ * ((x - L') / ξ) [MOD ξ] := by
                      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
                    _ = x := by omega
                simpa [Nat.ModEq] using hadd
              exact hr_mod.trans hxy_mod
          rcases Finset.mem_biUnion.mp (hG_sub hr_mem) with ⟨G, hGG, hrG⟩
          refine Finset.mem_biUnion.mpr ⟨f G, Finset.mem_image_of_mem f hGG,
            Finset.mem_filter.mpr ⟨hx, r, hrG, ?_⟩⟩
          have hx_eq : x = L' + ξ * ((x - L') / ξ) + (x - L') % ξ := by
            have hdm := Nat.div_add_mod (x - L') ξ
            omega
          have hr_eq : r + ξ * ((x - L') / ξ) = x := by omega
          rw [← hr_eq]
          simp [Nat.add_mul_mod_self_left]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp, by simp, by simp⟩

lemma isNPSIn_window_slice {β : Type} {z' : List β} {m A B : ℕ} {D : Finset ℕ}
    (hBz : B < z'.length) (hD : IsNPSIn z' A B (m + 1) D) (hne : D.Nonempty) (a : ℕ) :
    let ξ := (hD.2 hne).choose
    ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) ∧
      (∀ E ∈ F, IsNPSIn z' A B m E) ∧
      D.filter (fun x => a ≤ x ∧ x < a + ξ) ⊆ F.biUnion id := by
  dsimp only
  set ξ := (hD.2 hne).choose
  rcases (hD.2 hne).choose_spec with
    ⟨L, R, L₀, R₀, D₀, hξ, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi, hper, hD_LR, hD0, hmod⟩
  let S := D.filter (fun x => a ≤ x ∧ x < a + ξ)
  by_cases hSne : S.Nonempty
  · let u := S.min' hSne
    let v := S.max' hSne
    have hu_mem : u ∈ S := Finset.min'_mem S hSne
    have hv_mem : v ∈ S := Finset.max'_mem S hSne
    have huv : u ≤ v := Finset.min'_le S v hv_mem
    have hu_D : u ∈ D := (Finset.mem_filter.mp hu_mem).1
    have hv_D : v ∈ D := (Finset.mem_filter.mp hv_mem).1
    have hu_a := (Finset.mem_filter.mp hu_mem).2
    have hv_a := (Finset.mem_filter.mp hv_mem).2
    have hu_LR := hD_LR u hu_D
    have hv_LR := hD_LR v hv_D
    have ih_loc : ∀ A₁ B₁ A₂ B₂ (E : Finset ℕ),
        A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
        IsNPSIn z' A₁ B₁ m E → (∀ x ∈ E, A₂ ≤ x ∧ x ≤ B₂) →
        ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
          (∀ E' ∈ F, IsNPSIn z' A₂ B₂ m E') ∧ E ⊆ F.biUnion id :=
      fun A₁ B₁ A₂ B₂ E h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ E h1 h2 h3 h4 h5 h6
    rcases shift_cover_window ih_loc hξ hLL0 hL0R0 hR0R (by omega) hR0_xi hper hD0
      hu_LR.1 huv hv_LR.2 (by omega)
      (fun x hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩)
      (fun x hx => hmod x (Finset.mem_filter.mp hx).1) with ⟨F, hF_card, hF_nps, hF_sub⟩
    refine ⟨F.image id, Finset.card_image_le.trans hF_card, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_image.mp hE with ⟨E', hE', rfl⟩
      exact isNPSIn_widen (by omega) (by omega) (hF_nps E' hE')
    · intro x hx
      rcases Finset.mem_biUnion.mp (hF_sub hx) with ⟨E, hEF, hxE⟩
      exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_image_of_mem id hEF, hxE⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    change S ⊆ (∅ : Finset (Finset ℕ)).biUnion id
    rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp

def npsBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => 13 * 3 ^ (m + 1) * npsBound m

lemma nps_cb_bound {β : Type} (z' : List β) (CB : Finset ℕ)
    (hsparse : ∀ n₁ n₂ ξ : ℕ, n₁ ≤ n₂ → n₂ < z'.length → 0 < ξ →
      HasPeriod (listSlice z' n₁ (n₂ + 1)) ξ →
      ∃ A : Finset ℕ, A.card ≤ 13 ∧
        CB.filter (fun x => n₁ ≤ x ∧ x ≤ n₂) ⊆ A.biUnion (fun a => Finset.Ico a (a + ξ))) :
    ∀ m D, IsNPS z' m D → (D ∩ CB).card ≤ npsBound m := by
  intro m
  induction m with
  | zero =>
    intro D hD
    exact (Finset.card_le_card Finset.inter_subset_left).trans hD.2.2
  | succ m ih =>
    intro D ⟨hD_sub, hD_in⟩
    by_cases hne : D.Nonempty
    · have hz_pos : 0 < z'.length := by
        rcases hne with ⟨x₀, hx₀⟩
        have := Finset.mem_range.mp (hD_sub hx₀)
        omega
      set ξ := (hD_in.2 hne).choose
      have hspec := (hD_in.2 hne).choose_spec
      rcases hspec with
        ⟨L, R, L₀, R₀, D₀, hξ_pos, hAL, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi, hper, hD_LR, hD0, hmod⟩
      have hmin_lt : D.min' hne < z'.length := Finset.mem_range.mp (hD_sub (Finset.min'_mem D hne))
      have hmax_lt : D.max' hne < z'.length := Finset.mem_range.mp (hD_sub (Finset.max'_mem D hne))
      have hminmax : D.min' hne ≤ D.max' hne := Finset.min'_le D _ (Finset.max'_mem D hne)
      have hmin_LR := hD_LR (D.min' hne) (Finset.min'_mem D hne)
      have hmax_LR := hD_LR (D.max' hne) (Finset.max'_mem D hne)
      have hD_per : HasPeriod (listSlice z' (D.min' hne) (D.max' hne + 1)) ξ := by
        have hslice_eq : listSlice z' (D.min' hne) (D.max' hne + 1) =
            listSlice (listSlice z' L (R + 1)) (D.min' hne - L) (D.max' hne + 1 - L) := by
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        rw [hslice_eq]
        exact hasPeriod_listSlice hper
      rcases hsparse (D.min' hne) (D.max' hne) ξ hminmax hmax_lt hξ_pos hD_per with
        ⟨A, hA_card, hA_cov⟩
      have hDC_sub : D ∩ CB ⊆ A.biUnion (fun a => D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxD, hxCB⟩
        have hx_in : x ∈ CB.filter (fun x => D.min' hne ≤ x ∧ x ≤ D.max' hne) :=
          Finset.mem_filter.mpr ⟨hxCB, Finset.min'_le D x hxD, Finset.le_max' D x hxD⟩
        rcases Finset.mem_biUnion.mp (hA_cov hx_in) with ⟨a, haA, hxa⟩
        rw [Finset.mem_Ico] at hxa
        exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxD, hxa⟩, hxCB⟩⟩
      have hpiece : ∀ a ∈ A, (D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB).card ≤
          3 ^ (m + 1) * npsBound m := by
        intro a _
        rcases isNPSIn_window_slice (by omega : z'.length - 1 < z'.length) hD_in hne a with
          ⟨F, hF_card, hF_nps, hF_sub⟩
        have hsub2 : D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB ⊆ F.biUnion (fun E => E ∩ CB) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxF, hxCB⟩
          rcases Finset.mem_biUnion.mp (hF_sub hxF) with ⟨E, hEF, hxE⟩
          exact Finset.mem_biUnion.mpr ⟨E, hEF, Finset.mem_inter.mpr ⟨hxE, hxCB⟩⟩
        calc (D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB).card
            ≤ (F.biUnion (fun E => E ∩ CB)).card := Finset.card_le_card hsub2
          _ ≤ ∑ E ∈ F, (E ∩ CB).card := Finset.card_biUnion_le
          _ ≤ ∑ _E ∈ F, npsBound m := by
              refine Finset.sum_le_sum fun E hE => ih E ⟨fun x hx => ?_, hF_nps E hE⟩
              have hxb : 0 ≤ x ∧ x ≤ z'.length - 1 := by
                cases m with
                | zero => exact (hF_nps E hE).1 x hx
                | succ m => exact (hF_nps E hE).1 x hx
              exact Finset.mem_range.mpr (by omega)
          _ = F.card * npsBound m := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ 3 ^ (m + 1) * npsBound m := Nat.mul_le_mul_right _ hF_card
      calc (D ∩ CB).card
          ≤ (A.biUnion (fun a => D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB)).card :=
            Finset.card_le_card hDC_sub
        _ ≤ ∑ a ∈ A, (D.filter (fun x => a ≤ x ∧ x < a + ξ) ∩ CB).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, 3 ^ (m + 1) * npsBound m := Finset.sum_le_sum hpiece
        _ = A.card * (3 ^ (m + 1) * npsBound m) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 13 * (3 ^ (m + 1) * npsBound m) := Nat.mul_le_mul_right _ hA_card
        _ = npsBound (m + 1) := by simp [npsBound, Nat.mul_assoc]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- One padded palindromic extension step from positions in `D`. -/
noncomputable def PalStep {α : Type} (z' : List (Option α)) (D : Finset ℕ) : Finset ℕ :=
  (Finset.range z'.length).filter (fun n' =>
    ∃ n ∈ D, n < n' ∧ z'[n]? = some none ∧ z'[n']? = some none ∧
      IsPal (listSlice z' n (n' + 1)))

/-- Positions reachable in `m` padded palindromic steps from `0`. -/
noncomputable def V {α : Type} (z' : List (Option α)) : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => PalStep z' (V z' m)

lemma palFactorization_to_V {α : Type} {u : ℕ → α} {a' b' K : ℕ}
    (hab : a' ≤ b')
    (hK : ∀ i j, HasPalFactorization K (wordSlice u i j)) :
    let z' := wordSlice (padWord u) (2 * a') (2 * b' + 1)
    ∀ r, 2 * r < z'.length → ∃ m ≤ K, 2 * r ∈ V z' m := by
  intro z' r hr
  have hz'_len : z'.length = 2 * b' + 1 - 2 * a' := wordSlice_length _ _ _
  have hr_le : r ≤ b' - a' := by omega
  rcases hK a' (a' + r) with ⟨L, hL_len, hL_pal, hL_flat⟩
  have hsum_len : L.length ≤ K ∧ L.flatten.length = r := by
    refine ⟨hL_len, ?_⟩
    rw [hL_flat, wordSlice_length]
    omega
  clear hL_len
  suffices h : ∀ (Ls : List (List α)) (t : ℕ),
      (∀ x ∈ Ls, x ≠ [] ∧ x.reverse = x) →
      Ls.flatten = wordSlice u a' (a' + t) →
      a' + t ≤ b' →
      2 * t ∈ V z' Ls.length by
    exact ⟨L.length, hsum_len.1, h L r hL_pal hL_flat (by omega)⟩
  intro Ls
  induction Ls using List.reverseRecOn with
  | nil =>
    intro t _ ht _
    simp only [List.flatten_nil] at ht
    have ht0 : t = 0 := by
      have hlen := congr_arg List.length ht
      simp only [List.length_nil, wordSlice_length] at hlen
      omega
    subst ht0
    simp [V]
  | append_singleton Ls' p ih =>
    intro t hp hflat ht_le
    simp only [List.flatten_append, List.flatten_singleton, List.length_append, List.length_singleton] at hflat ⊢
    have hp_info : p ≠ [] ∧ p.reverse = p := hp p (by simp)
    have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_info.1
    have hflat_len := congr_arg List.length hflat
    rw [List.length_append, wordSlice_length] at hflat_len
    have hp_le_t : p.length ≤ t := by omega
    let t' := t - p.length
    have ht_eq : t = t' + p.length := by omega
    have hcat : wordSlice u a' (a' + t') ++ wordSlice u (a' + t') (a' + t) = wordSlice u a' (a' + t) :=
      wordSlice_append u (by omega) (by omega)
    have hLs'_eq : Ls'.flatten = wordSlice u a' (a' + t') := by
      rw [← hcat] at hflat
      have hlen1 : Ls'.flatten.length = (wordSlice u a' (a' + t')).length := by
        rw [wordSlice_length]; omega
      have htake := congr_arg (List.take Ls'.flatten.length) hflat
      rw [List.take_left, hlen1, List.take_left] at htake
      exact htake
    have hp_eq : p = wordSlice u (a' + t') (a' + t) := by
      rw [← hcat, hLs'_eq] at hflat
      exact List.append_cancel_left hflat
    have hprev := ih t' (fun x hx => hp x (by simp [hx])) hLs'_eq (by omega)
    simp only [V, PalStep, Finset.mem_filter, Finset.mem_range]
    refine ⟨by rw [hz'_len]; omega, 2 * t', hprev, by omega, ?_, ?_, ?_⟩
    · have h2t' : 2 * t' < z'.length := by rw [hz'_len]; omega
      rw [List.getElem?_eq_getElem h2t']
      simp only [z', wordSlice_getElem, padWord]
      have : (2 * a' + 2 * t') % 2 = 0 := by omega
      simp [this]
    · have h2t : 2 * t < z'.length := by rw [hz'_len]; omega
      rw [List.getElem?_eq_getElem h2t]
      simp only [z', wordSlice_getElem, padWord]
      have : (2 * a' + 2 * t) % 2 = 0 := by omega
      simp [this]
    · have hslice_eq : listSlice z' (2 * t') (2 * t + 1) = padList p := by
        simp only [z']
        rw [listSlice_wordSlice _ (by omega) (by omega)]
        have h1 : 2 * a' + 2 * t' = 2 * (a' + t') := by omega
        have h2 : 2 * a' + (2 * t + 1) = 2 * (a' + t) + 1 := by omega
        rw [h1, h2, wordSlice_padWord u (by omega), ← hp_eq]
      rw [hslice_eq]
      exact padList_isPal hp_info.2

lemma lowOrder_reduction_mod {β : Type} :
    ∀ N (q : List β), q.length ≤ N → (hne : q ≠ []) → IsPal q →
      let d := Nat.find (exists_period_self hne)
      ∃ L' ∈ lowOrderLengths q,
        L' ≤ q.length ∧ q.length % d = L' % d ∧
        ∃ hne' : q.take L' ≠ [], Nat.find (exists_period_self hne') = d := by
  intro N
  induction N with
  | zero =>
    intro q hlen hne _
    have : q.length = 0 := by omega
    exact absurd (List.length_eq_zero_iff.mp this) hne
  | succ N ih =>
    intro q hlen hne hpal
    dsimp only
    set d := Nat.find (exists_period_self hne)
    have hd_per : HasPeriod q d := Nat.find_spec (exists_period_self hne)
    have hd_min : ∀ d' < d, ¬ HasPeriod q d' := fun d' hd' => Nat.find_min (exists_period_self hne) hd'
    have hd_pos : 0 < d := hd_per.1
    by_cases hord : q.length < 3 * d
    · have hq_lo : IsLowOrderPal q := ⟨hne, hpal, fun p hp => by
        have hdp : d ≤ p := by
          by_contra hlt
          exact hd_min p (Nat.lt_of_not_le hlt) hp
        omega⟩
      have hmem : q.length ∈ lowOrderLengths q := by
        simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨List.length_pos_of_ne_nil hne, le_rfl⟩, by simpa using hq_lo⟩
      have hne' : q.take q.length ≠ [] := by simpa using hne
      refine ⟨q.length, hmem, le_rfl, rfl, hne', ?_⟩
      apply le_antisymm
      · exact Nat.find_le (hasPeriod_take hd_per)
      · by_contra hlt
        have hlt' : Nat.find (exists_period_self hne') < d := Nat.lt_of_not_le hlt
        have hspec : HasPeriod (q.take q.length) (Nat.find (exists_period_self hne')) :=
          Nat.find_spec (exists_period_self hne')
        have hspec' : HasPeriod q (Nat.find (exists_period_self hne')) := by
          simpa only [List.take_length] using hspec
        exact hd_min _ hlt' hspec'
    · have h3d : 3 * d ≤ q.length := Nat.le_of_not_lt hord
      let q₁ := q.take (q.length - d)
      have hq₁_len : q₁.length = q.length - d := by simp [q₁]
      have hq₁_ne : q₁ ≠ [] := by
        rw [← List.length_eq_zero_iff.ne]
        omega
      have hq₁_pal : IsPal q₁ := pal_prefix_of_period hpal hd_per (by omega)
      have hq₁_per : HasPeriod q₁ d := hasPeriod_take hd_per
      have hd_eq : Nat.find (exists_period_self hq₁_ne) = d := by
        apply le_antisymm
        · exact Nat.find_le hq₁_per
        · by_contra hlt
          set d' := Nat.find (exists_period_self hq₁_ne)
          have hd'_lt : d' < d := Nat.lt_of_not_le hlt
          have hd'_per : HasPeriod q₁ d' := Nat.find_spec (exists_period_self hq₁_ne)
          have hfw := fine_wilf hd'_per hq₁_per (by
            have : Nat.gcd d' d ≥ 1 := Nat.gcd_pos_of_pos_right d' hd_pos
            omega)
          set g := Nat.gcd d' d
          have hg_lt : g < d := lt_of_le_of_lt (Nat.gcd_le_left d hd'_per.1) hd'_lt
          have hg_dvd : g ∣ d := Nat.gcd_dvd_right d' d
          have hq_g : HasPeriod q g := by
            refine ⟨hfw.1, fun i hi => ?_⟩
            have hi_mod_lt : i % d < q₁.length := by
              have := Nat.mod_lt i hd_pos
              omega
            have hig_mod_lt : (i + g) % d < q₁.length := by
              have := Nat.mod_lt (i + g) hd_pos
              omega
            have hmod_g : (i % d) % g = ((i + g) % d) % g := by
              rw [Nat.mod_mod_of_dvd _ hg_dvd, Nat.mod_mod_of_dvd _ hg_dvd]
              rw [Nat.add_mod_right]
            have h1 : q[i] = q[i % d] :=
              hasPeriod_eq_of_mod hd_per (by omega) (by omega) (Nat.mod_mod i d).symm
            have h2 : q[i % d]'(by omega) = q₁[i % d]'hi_mod_lt :=
              (List.getElem_take : _).symm
            have h3 : q₁[i % d]'hi_mod_lt = q₁[(i + g) % d]'hig_mod_lt :=
              hasPeriod_eq_of_mod hfw hi_mod_lt hig_mod_lt hmod_g
            have h4 : q₁[(i + g) % d]'hig_mod_lt = q[(i + g) % d]'(by omega) :=
              List.getElem_take
            have h5 : q[(i + g) % d]'(by omega) = q[i + g] :=
              hasPeriod_eq_of_mod hd_per (by omega) hi (Nat.mod_mod (i + g) d)
            exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
          exact hd_min g hg_lt hq_g
      rcases ih q₁ (by omega) hq₁_ne hq₁_pal with ⟨L', hL'_mem, hL'_le, hL'_mod, hne', hL'_d⟩
      rw [hd_eq] at hL'_mod hL'_d
      have htake_eq : q.take L' = q₁.take L' := by
        simp only [q₁, List.take_take]
        congr 1
        omega
      have hL'_mem_q : L' ∈ lowOrderLengths q := by
        simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc] at hL'_mem ⊢
        refine ⟨⟨hL'_mem.1.1, by omega⟩, ?_⟩
        rw [htake_eq]
        exact hL'_mem.2
      have hne_q : q.take L' ≠ [] := by rwa [htake_eq]
      have hmod_q : q.length % d = L' % d := by
        have hq_eq : q.length = q₁.length + d := by omega
        rw [hq_eq, Nat.add_mod_right]
        exact hL'_mod
      refine ⟨L', hL'_mem_q, by omega, hmod_q, hne_q, ?_⟩
      apply le_antisymm
      · have hspec : HasPeriod (q₁.take L') d := by
          rw [← hL'_d]; exact Nat.find_spec (exists_period_self hne')
        have hspec' : HasPeriod (q.take L') d := by
          simpa only [htake_eq] using hspec
        exact Nat.find_le hspec'
      · by_contra hlt
        have hlt' : Nat.find (exists_period_self hne_q) < d := Nat.lt_of_not_le hlt
        have hspec : HasPeriod (q.take L') (Nat.find (exists_period_self hne_q)) :=
          Nat.find_spec (exists_period_self hne_q)
        have hspec' : HasPeriod (q₁.take L') (Nat.find (exists_period_self hne_q)) := by
          simpa only [htake_eq] using hspec
        have hle : Nat.find (exists_period_self hne') ≤ Nat.find (exists_period_self hne_q) :=
          Nat.find_le hspec'
        omega

lemma exists_mod_witness_in_range {ξ a n : ℕ} (hξ : 0 < ξ) :
    ∃ r < ξ, (a + r) % ξ = n % ξ := by
  let r := (n % ξ + ξ - a % ξ) % ξ
  refine ⟨r, Nat.mod_lt _ hξ, ?_⟩
  have ha_lt : a % ξ < ξ := Nat.mod_lt a hξ
  have h1 : a + r ≡ a % ξ + (n % ξ + ξ - a % ξ) [MOD ξ] := by
    have hmod_r : r ≡ n % ξ + ξ - a % ξ [MOD ξ] := Nat.mod_modEq _ ξ
    have hmod_a : a ≡ a % ξ [MOD ξ] := (Nat.mod_modEq a ξ).symm
    exact hmod_a.add hmod_r
  have h2 : a % ξ + (n % ξ + ξ - a % ξ) = n % ξ + ξ := by omega
  have h3 : (n % ξ + ξ) % ξ = n % ξ := by
    rw [Nat.add_mod_right, Nat.mod_mod]
  exact (h1.trans (by simp [Nat.ModEq, h2, h3]))

lemma hasPeriod_of_subslice_dvd {β : Type} {W : List β} {ξ₀ g a b : ℕ}
    (hper : HasPeriod W ξ₀) (hg : 0 < g) (hdvd : g ∣ ξ₀)
    (hab : a + ξ₀ ≤ b) (hb : b ≤ W.length)
    (hsub : HasPeriod (listSlice W a b) g) :
    HasPeriod W g := by
  refine ⟨hg, fun i hi => ?_⟩
  rcases exists_mod_witness_in_range (n := i) (a := a) hper.1 with ⟨r₁, hr₁, hmod1⟩
  rcases exists_mod_witness_in_range (n := i + g) (a := a) hper.1 with ⟨r₂, hr₂, hmod2⟩
  have hlen_sub : (listSlice W a b).length = b - a := listSlice_length _ (by omega) hb
  have hr1_len : r₁ < (listSlice W a b).length := by rw [hlen_sub]; omega
  have hr2_len : r₂ < (listSlice W a b).length := by rw [hlen_sub]; omega
  have h1 : W[i] = W[a + r₁]'(by omega) :=
    hasPeriod_eq_of_mod hper (by omega) (by omega) hmod1.symm
  have h2 : W[a + r₁]'(by omega) = (listSlice W a b)[r₁]'hr1_len :=
    (listSlice_getElem W hr1_len (by omega)).symm
  have hmod_g : r₁ % g = r₂ % g := by
    have h1g : (a + r₁) % g = i % g := by
      rw [← Nat.mod_mod_of_dvd (a + r₁) hdvd, hmod1, Nat.mod_mod_of_dvd i hdvd]
    have h2g : (a + r₂) % g = (i + g) % g := by
      rw [← Nat.mod_mod_of_dvd (a + r₂) hdvd, hmod2, Nat.mod_mod_of_dvd (i + g) hdvd]
    have h12 : (r₁ + a) % g = (r₂ + a) % g := by
      rw [Nat.add_comm r₁ a, Nat.add_comm r₂ a, h1g, h2g, Nat.add_mod_right]
    exact Nat.ModEq.add_right_cancel' a h12
  have h3 : (listSlice W a b)[r₁]'hr1_len = (listSlice W a b)[r₂]'hr2_len :=
    hasPeriod_eq_of_mod hsub hr1_len hr2_len hmod_g
  have h4 : (listSlice W a b)[r₂]'hr2_len = W[a + r₂]'(by omega) :=
    listSlice_getElem W hr2_len (by omega)
  have h5 : W[a + r₂]'(by omega) = W[i + g] :=
    hasPeriod_eq_of_mod hper (by omega) hi hmod2
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

lemma eq_of_equal_factors_minPer {β : Type} {W : List β} (hW : W ≠ [])
    (a₁ a₂ : ℕ) (ha12 : a₁ ≤ a₂)
    (hdiff : a₂ - a₁ < Nat.find (exists_period_self hW))
    (ha2 : a₂ + Nat.find (exists_period_self hW) ≤ W.length)
    (heq : listSlice W a₁ (a₁ + Nat.find (exists_period_self hW)) =
           listSlice W a₂ (a₂ + Nat.find (exists_period_self hW))) :
    a₁ = a₂ := by
  set ξ₀ := Nat.find (exists_period_self hW)
  have hper₀ : HasPeriod W ξ₀ := Nat.find_spec (exists_period_self hW)
  have hmin₀ : ∀ d < ξ₀, ¬ HasPeriod W d := fun d hd => Nat.find_min (exists_period_self hW) hd
  by_contra hne
  let d := a₂ - a₁
  have hd_pos : 0 < d := by omega
  have hd_lt : d < ξ₀ := hdiff
  have hper_d : HasPeriod W d := by
    refine ⟨hd_pos, fun i hi => ?_⟩
    rcases exists_mod_witness_in_range (n := i) (a := a₁) hper₀.1 with ⟨r, hr, hmod⟩
    have hlen1 : (listSlice W a₁ (a₁ + ξ₀)).length = ξ₀ := by
      rw [listSlice_length _ (by omega) (by omega)]; omega
    have hlen2 : (listSlice W a₂ (a₂ + ξ₀)).length = ξ₀ := by
      rw [listSlice_length _ (by omega) ha2]; omega
    have hr1 : r < (listSlice W a₁ (a₁ + ξ₀)).length := by rw [hlen1]; exact hr
    have hr2 : r < (listSlice W a₂ (a₂ + ξ₀)).length := by rw [hlen2]; exact hr
    have h1 : W[i] = W[a₁ + r]'(by omega) :=
      hasPeriod_eq_of_mod hper₀ (by omega) (by omega) hmod.symm
    have h2 : W[a₁ + r]'(by omega) = (listSlice W a₁ (a₁ + ξ₀))[r]'hr1 :=
      (listSlice_getElem W hr1 (by omega)).symm
    have h3 : (listSlice W a₁ (a₁ + ξ₀))[r]'hr1 = (listSlice W a₂ (a₂ + ξ₀))[r]'hr2 := by
      have hcongr := congr_arg (fun l : List β => l[r]?) heq
      rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at hcongr
      exact Option.some.inj hcongr
    have h4 : (listSlice W a₂ (a₂ + ξ₀))[r]'hr2 = W[a₂ + r]'(by omega) :=
      listSlice_getElem W hr2 (by omega)
    have hmod_d : (a₂ + r) % ξ₀ = (i + d) % ξ₀ := by
      have hmod' : (a₁ + r) + d ≡ i + d [MOD ξ₀] := Nat.ModEq.add_right d hmod
      have heq_ar : a₁ + r + d = a₂ + r := by omega
      rwa [heq_ar] at hmod'
    have h5 : W[a₂ + r]'(by omega) = W[i + d] :=
      hasPeriod_eq_of_mod hper₀ (by omega) hi hmod_d
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  exact hmin₀ d hd_lt hper_d

lemma unique_pal_sum_mod_minPer {β : Type} {z' : List β} {L_per R_per ξ₀ n₁ n'₁ n₂ n'₂ : ℕ}
    (hLR : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hW : listSlice z' L_per (R_per + 1) ≠ [])
    (hmin : ξ₀ = Nat.find (exists_period_self hW))
    (hn1 : L_per ≤ n₁) (hn1' : n₁ ≤ n'₁) (hn1R : n'₁ ≤ R_per) (hξ1 : ξ₀ ≤ n'₁ - n₁ + 1)
    (hn2 : L_per ≤ n₂) (hn2' : n₂ ≤ n'₂) (hn2R : n'₂ ≤ R_per) (hξ2 : ξ₀ ≤ n'₂ - n₂ + 1)
    (hpal1 : IsPal (listSlice z' n₁ (n'₁ + 1)))
    (hpal2 : IsPal (listSlice z' n₂ (n'₂ + 1))) :
    (n₁ + n'₁) % ξ₀ = (n₂ + n'₂) % ξ₀ := by
  let W := listSlice z' L_per (R_per + 1)
  have hper₀ : HasPeriod W ξ₀ := by rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  have hmin₀ : ∀ d < ξ₀, ¬ HasPeriod W d := by rw [hmin]; exact fun d hd => Nat.find_min (exists_period_self hW) hd
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  by_contra hne
  wlog hlt : (n₁ + n'₁) % ξ₀ < (n₂ + n'₂) % ξ₀ generalizing n₁ n'₁ n₂ n'₂
  · exact this hn2 hn2' hn2R hξ2 hn1 hn1' hn1R hξ1 hpal2 hpal1 (Ne.symm hne) (by omega)
  have hlenW : W.length = R_per + 1 - L_per := listSlice_length _ (by omega) (by omega)
  have hget_W : ∀ x (hx1 : L_per ≤ x) (hx2 : x ≤ R_per),
      W[x - L_per]'(by rw [hlenW]; omega) = z'[x]'(by omega) := by
    intro x hx1 hx2
    rw [listSlice_getElem _ (by rw [hlenW]; omega) (by omega)]
    exact list_getElem_congr (by omega) (by omega) (by omega)
  have hW_eq : ∀ a b (ha1 : L_per ≤ a) (ha2 : a ≤ R_per) (hb1 : L_per ≤ b) (hb2 : b ≤ R_per),
      a % ξ₀ = b % ξ₀ → z'[a]'(by omega) = z'[b]'(by omega) := by
    intro a b ha1 ha2 hb1 hb2 hmod
    have hmod_W : (a - L_per) % ξ₀ = (b - L_per) % ξ₀ := by
      simpa using nat_sub_add_mod_eq (B := 0) ha1 hb1 hmod
    have hp := hasPeriod_eq_of_mod hper₀ (by rw [hlenW]; omega) (by rw [hlenW]; omega) hmod_W
    rwa [hget_W a ha1 ha2, hget_W b hb1 hb2] at hp
  have hrefl1 : ∀ y (hy1 : n₁ ≤ y) (hy2 : y ≤ n'₁),
      z'[y]'(by omega) = z'[n₁ + n'₁ - y]'(by omega) := by
    intro y hy1 hy2
    have hlen1 : (listSlice z' n₁ (n'₁ + 1)).length = n'₁ + 1 - n₁ :=
      listSlice_length _ (by omega) (by omega)
    have hidx : y - n₁ < (listSlice z' n₁ (n'₁ + 1)).length := by rw [hlen1]; omega
    have hp := pal_getElem hpal1 hidx
    rw [listSlice_getElem _ hidx (by omega),
      listSlice_getElem _ (by rw [hlen1]; omega) (by omega)] at hp
    exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
      (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen1]; omega)))
  have hrefl2 : ∀ y (hy1 : n₂ ≤ y) (hy2 : y ≤ n'₂),
      z'[y]'(by omega) = z'[n₂ + n'₂ - y]'(by omega) := by
    intro y hy1 hy2
    have hlen2 : (listSlice z' n₂ (n'₂ + 1)).length = n'₂ + 1 - n₂ :=
      listSlice_length _ (by omega) (by omega)
    have hidx : y - n₂ < (listSlice z' n₂ (n'₂ + 1)).length := by rw [hlen2]; omega
    have hp := pal_getElem hpal2 hidx
    rw [listSlice_getElem _ hidx (by omega),
      listSlice_getElem _ (by rw [hlen2]; omega) (by omega)] at hp
    exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
      (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen2]; omega)))
  let d := (n₂ + n'₂) % ξ₀ - (n₁ + n'₁) % ξ₀
  have hd_pos : 0 < d := by omega
  have hd_lt : d < ξ₀ := by
    have := Nat.mod_lt (n₂ + n'₂) hξ₀_pos
    omega
  have hper_d : HasPeriod W d := by
    refine ⟨hd_pos, fun i hi => ?_⟩
    rw [hlenW] at hi
    let x := L_per + i
    have hx1 : L_per ≤ x := by omega
    have hx2 : x + d ≤ R_per := by omega
    rcases exists_mod_witness_in_range (n := x) (a := n₁) hξ₀_pos with ⟨r₁, hr₁, hmod1⟩
    let y₁ := n₁ + r₁
    have hy₁_b : n₁ ≤ y₁ ∧ y₁ ≤ n'₁ := ⟨by omega, by omega⟩
    let m₁ := n₁ + n'₁ - y₁
    have hm₁_b : n₁ ≤ m₁ ∧ m₁ ≤ n'₁ := ⟨by omega, by omega⟩
    rcases exists_mod_witness_in_range (n := m₁) (a := n₂) hξ₀_pos with ⟨r₂, hr₂, hmod2⟩
    let y₂ := n₂ + r₂
    have hy₂_b : n₂ ≤ y₂ ∧ y₂ ≤ n'₂ := ⟨by omega, by omega⟩
    let m₂ := n₂ + n'₂ - y₂
    have hm₂_b : n₂ ≤ m₂ ∧ m₂ ≤ n'₂ := ⟨by omega, by omega⟩
    have hm2_mod : m₂ % ξ₀ = (x + d) % ξ₀ := by
      have hc1 : (n₁ + n'₁) % ξ₀ + d = (n₂ + n'₂) % ξ₀ := by omega
      have hstep : m₂ + (n₁ + n'₁) ≡ (x + d) + (n₁ + n'₁) [MOD ξ₀] := by
        have hsum1 : m₁ + y₁ = n₁ + n'₁ := by omega
        have hsum2 : m₂ + y₂ = n₂ + n'₂ := by omega
        have hy1_x : y₁ ≡ x [MOD ξ₀] := hmod1
        have hy2_m1 : y₂ ≡ m₁ [MOD ξ₀] := hmod2
        calc m₂ + (n₁ + n'₁)
            = m₂ + m₁ + y₁ := by rw [← hsum1]; ring
          _ ≡ m₂ + y₂ + x [MOD ξ₀] := (Nat.ModEq.add_left m₂ hy2_m1.symm).add hy1_x
          _ = (n₂ + n'₂) + x := by rw [hsum2]
          _ ≡ (n₂ + n'₂) % ξ₀ + x [MOD ξ₀] := (Nat.mod_modEq _ ξ₀).symm.add_right x
          _ = ((n₁ + n'₁) % ξ₀ + d) + x := by rw [hc1]
          _ ≡ (n₁ + n'₁ + d) + x [MOD ξ₀] := ((Nat.mod_modEq _ ξ₀).add_right d).add_right x
          _ = (x + d) + (n₁ + n'₁) := by ring
      exact Nat.ModEq.add_right_cancel' (n₁ + n'₁) hstep
    have hzx : z'[x]'(by omega) = z'[y₁]'(by omega) :=
      hW_eq x y₁ hx1 (by omega) (by omega) (by omega) hmod1.symm
    have hzy1 : z'[y₁]'(by omega) = z'[m₁]'(by omega) :=
      hrefl1 y₁ hy₁_b.1 hy₁_b.2
    have hzm1 : z'[m₁]'(by omega) = z'[y₂]'(by omega) :=
      hW_eq m₁ y₂ (by omega) (by omega) (by omega) (by omega) hmod2.symm
    have hzy2 : z'[y₂]'(by omega) = z'[m₂]'(by omega) :=
      hrefl2 y₂ hy₂_b.1 hy₂_b.2
    have hzm2 : z'[m₂]'(by omega) = z'[x + d]'(by omega) :=
      hW_eq m₂ (x + d) (by omega) (by omega) (by omega) hx2 hm2_mod
    have hget_l : W[i]'(by rw [hlenW]; omega) = z'[x]'(by omega) := by
      have := hget_W x (by omega) (by omega)
      simpa [x] using this
    have hget_r : W[i + d]'(by rw [hlenW]; omega) = z'[x + d]'(by omega) := by
      have := hget_W (x + d) (by omega) hx2
      simpa [x, show L_per + i + d - L_per = i + d by omega] using this
    rw [hget_l, hget_r]
    exact hzx.trans (hzy1.trans (hzm1.trans (hzy2.trans hzm2)))
  exact hmin₀ d hd_lt hper_d

lemma pal_of_sum_mod_period {β : Type} {z' : List β} {L_per R_per ξ₀ n₁ n'₁ a b : ℕ}
    (hper : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀)
    (hRz : R_per < z'.length)
    (hn1 : L_per ≤ n₁) (hn1' : n₁ ≤ n'₁) (hn1R : n'₁ ≤ R_per) (hξ1 : ξ₀ ≤ n'₁ - n₁ + 1)
    (hpal1 : IsPal (listSlice z' n₁ (n'₁ + 1)))
    (haL : L_per ≤ a) (hab : a ≤ b) (hbR : b ≤ R_per)
    (hmod : (a + b) % ξ₀ = (n₁ + n'₁) % ξ₀) :
    IsPal (listSlice z' a (b + 1)) := by
  let W := listSlice z' L_per (R_per + 1)
  have hlenW : W.length = R_per + 1 - L_per := listSlice_length _ (by omega) (by omega)
  have hget_W : ∀ x (hx1 : L_per ≤ x) (hx2 : x ≤ R_per),
      W[x - L_per]'(by rw [hlenW]; omega) = z'[x]'(by omega) := by
    intro x hx1 hx2
    rw [listSlice_getElem _ (by rw [hlenW]; omega) (by omega)]
    exact list_getElem_congr (by omega) (by omega) (by omega)
  have hW_eq : ∀ u v (hu1 : L_per ≤ u) (hu2 : u ≤ R_per) (hv1 : L_per ≤ v) (hv2 : v ≤ R_per),
      u % ξ₀ = v % ξ₀ → z'[u]'(by omega) = z'[v]'(by omega) := by
    intro u v hu1 hu2 hv1 hv2 hmuv
    have hmod_W : (u - L_per) % ξ₀ = (v - L_per) % ξ₀ := by
      simpa using nat_sub_add_mod_eq (B := 0) hu1 hv1 hmuv
    have hp := hasPeriod_eq_of_mod hper (by rw [hlenW]; omega) (by rw [hlenW]; omega) hmod_W
    rwa [hget_W u hu1 hu2, hget_W v hv1 hv2] at hp
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hlen_ab : (listSlice z' a (b + 1)).length = b + 1 - a :=
      listSlice_length _ (by omega) (by omega)
    rw [List.length_reverse, hlen_ab] at hk1
    rw [hlen_ab] at hk2
    rw [List.getElem_reverse (by rw [List.length_reverse, hlen_ab]; exact hk1)]
    have hk_rev : b + 1 - a - 1 - k < (listSlice z' a (b + 1)).length := by rw [hlen_ab]; omega
    have hk_fwd : k < (listSlice z' a (b + 1)).length := by rw [hlen_ab]; omega
    have hget_rev : (listSlice z' a (b + 1))[(listSlice z' a (b + 1)).length - 1 - k]'(by rw [hlen_ab]; omega) =
        (listSlice z' a (b + 1))[b + 1 - a - 1 - k]'hk_rev :=
      list_getElem_congr (by rw [hlen_ab]; omega) hk_rev (by rw [hlen_ab])
    rw [hget_rev, listSlice_getElem _ hk_rev (by omega), listSlice_getElem _ hk_fwd (by omega)]
    have hidx_rev : a + (b + 1 - a - 1 - k) = b - k := by omega
    have hz_eq_rev : z'[a + (b + 1 - a - 1 - k)]'(by omega) = z'[b - k]'(by omega) :=
      list_getElem_congr (by omega) (by omega) hidx_rev
    rw [hz_eq_rev]
    rcases exists_mod_witness_in_range (n := a + k) (a := n₁) hper.1 with ⟨r, hr, hmod_r⟩
    let y := n₁ + r
    have hy_b : n₁ ≤ y ∧ y ≤ n'₁ := ⟨by omega, by omega⟩
    let m := n₁ + n'₁ - y
    have hm_b : n₁ ≤ m ∧ m ≤ n'₁ := ⟨by omega, by omega⟩
    have hlen1 : (listSlice z' n₁ (n'₁ + 1)).length = n'₁ + 1 - n₁ :=
      listSlice_length _ (by omega) (by omega)
    have hrefl_y : z'[y]'(by omega) = z'[m]'(by omega) := by
      have hidx : y - n₁ < (listSlice z' n₁ (n'₁ + 1)).length := by rw [hlen1]; omega
      have hp := pal_getElem hpal1 hidx
      rw [listSlice_getElem _ hidx (by omega),
        listSlice_getElem _ (by rw [hlen1]; omega) (by omega)] at hp
      exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
        (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen1]; omega)))
    have hm_mod : m % ξ₀ = (b - k) % ξ₀ := by
      have hstep : m + (a + k) ≡ (b - k) + (a + k) [MOD ξ₀] := by
        have hsum : m + y = n₁ + n'₁ := by omega
        have hsum_ab : b - k + (a + k) = a + b := by omega
        calc m + (a + k)
            ≡ m + y [MOD ξ₀] := Nat.ModEq.add_left m hmod_r.symm
          _ = n₁ + n'₁ := hsum
          _ ≡ a + b [MOD ξ₀] := hmod.symm
          _ = b - k + (a + k) := hsum_ab.symm
      exact Nat.ModEq.add_right_cancel' (a + k) hstep
    have h1 : z'[b - k]'(by omega) = z'[m]'(by omega) :=
      hW_eq (b - k) m (by omega) (by omega) (by omega) (by omega) hm_mod.symm
    have h2 : z'[m]'(by omega) = z'[y]'(by omega) := hrefl_y.symm
    have h3 : z'[y]'(by omega) = z'[a + k]'(by omega) :=
      hW_eq y (a + k) (by omega) (by omega) (by omega) (by omega) hmod_r
    exact h1.trans (h2.trans h3)

lemma exists_max_right_prolongation {β : Type} {z' : List β} {L R ξ : ℕ}
    (_hLR : L ≤ R) (hRz : R < z'.length) (hper : HasPeriod (listSlice z' L (R + 1)) ξ) :
    ∃ R_per, R ≤ R_per ∧ R_per < z'.length ∧
      HasPeriod (listSlice z' L (R_per + 1)) ξ ∧
      (R_per + 1 = z'.length ∨ ¬ HasPeriod (listSlice z' L (R_per + 2)) ξ) := by
  let S := (Finset.Ico R z'.length).filter (fun R' => HasPeriod (listSlice z' L (R' + 1)) ξ)
  have hSne : S.Nonempty := ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hRz⟩, hper⟩⟩
  let R_per := S.max' hSne
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hIco := Finset.mem_Ico.mp hmem.1
  refine ⟨R_per, hIco.1, hIco.2, hmem.2, ?_⟩
  by_cases htop : R_per + 1 = z'.length
  · exact Or.inl htop
  · right
    intro hper_next
    have hmem_next : R_per + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hper_next⟩
    have hle := Finset.le_max' S (R_per + 1) hmem_next
    omega

lemma max_prolongation_break {β : Type} {z' : List β} {L R_per ξ ξ₀ : ℕ}
    (_hLR : L ≤ R_per) (hR_lt : R_per + 1 < z'.length)
    (hper₀ : HasPeriod (listSlice z' L (R_per + 1)) ξ₀)
    (hdvd : ξ₀ ∣ ξ) (hξ_pos : 0 < ξ)
    (hnot : ¬ HasPeriod (listSlice z' L (R_per + 2)) ξ) :
    L + ξ₀ ≤ R_per + 1 ∧ L + ξ ≤ R_per + 1 ∧
      z'[R_per + 1 - ξ₀]'(by omega) ≠ z'[R_per + 1]'hR_lt := by
  have hper_xi : HasPeriod (listSlice z' L (R_per + 1)) ξ := by
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hk; omega
    have hmult := hasPeriod_multiple hper₀ k hk_pos
    rwa [Nat.mul_comm, ← hk] at hmult
  have hL_xi : L + ξ ≤ R_per + 1 := by
    by_contra hlt
    apply hnot
    refine ⟨hξ_pos, fun i hi => ?_⟩
    rw [listSlice_length _ (by omega) (by omega)] at hi
    omega
  have hL_xi0 : L + ξ₀ ≤ R_per + 1 := by
    have := Nat.le_of_dvd hξ_pos hdvd
    omega
  refine ⟨hL_xi0, hL_xi, fun heq => ?_⟩
  apply hnot
  refine ⟨hξ_pos, fun i hi => ?_⟩
  have hlen2 : (listSlice z' L (R_per + 2)).length = R_per + 2 - L :=
    listSlice_length _ (by omega) (by omega)
  rw [hlen2] at hi
  rw [listSlice_getElem _ (by rw [hlen2]; omega) (by omega),
    listSlice_getElem _ (by rw [hlen2]; omega) (by omega)]
  by_cases hlast : L + i + ξ < R_per + 1
  · have hlen1 : (listSlice z' L (R_per + 1)).length = R_per + 1 - L :=
      listSlice_length _ (by omega) (by omega)
    have hp := hper_xi.2 i (by rw [hlen1]; omega)
    rw [listSlice_getElem _ (by rw [hlen1]; omega) (by omega),
      listSlice_getElem _ (by rw [hlen1]; omega) (by omega)] at hp
    exact hp
  · have hi_eq : L + i + ξ = R_per + 1 := by omega
    have hidx1 : L + i = R_per + 1 - ξ := by omega
    have hlen1 : (listSlice z' L (R_per + 1)).length = R_per + 1 - L :=
      listSlice_length _ (by omega) (by omega)
    have hmod_sub : (R_per + 1 - ξ - L) % ξ₀ = (R_per + 1 - ξ₀ - L) % ξ₀ := by
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; simp at hk; omega
      have hkx : (k - 1) * ξ₀ + ξ₀ = ξ := by
        cases k with
        | zero => omega
        | succ k => simp [Nat.mul_add, Nat.mul_comm, hk]
      have hsub_add : R_per + 1 - ξ - L + (k - 1) * ξ₀ = R_per + 1 - ξ₀ - L := by omega
      rw [← hsub_add, Nat.add_mul_mod_self_right]
    have hlt1 : R_per + 1 - ξ - L < (listSlice z' L (R_per + 1)).length := by
      rw [hlen1]; have := hper₀.1; omega
    have hlt2 : R_per + 1 - ξ₀ - L < (listSlice z' L (R_per + 1)).length := by
      rw [hlen1]; have := hper₀.1; omega
    have hp0 := hasPeriod_eq_of_mod hper₀ hlt1 hlt2 hmod_sub
    rw [listSlice_getElem _ hlt1 (by omega), listSlice_getElem _ hlt2 (by omega)] at hp0
    have h1 : z'[L + i]'(by omega) = z'[L + (R_per + 1 - ξ - L)]'(by omega) :=
      list_getElem_congr (by omega) (by omega) (by omega)
    have h2 : z'[L + (R_per + 1 - ξ₀ - L)]'(by omega) = z'[R_per + 1 - ξ₀]'(by omega) :=
      list_getElem_congr (by omega) (by omega) (by omega)
    have h3 : z'[R_per + 1]'hR_lt = z'[L + (i + ξ)]'(by omega) :=
      list_getElem_congr (by omega) (by omega) (by omega)
    exact h1.trans (hp0.trans (h2.trans (heq.trans h3)))

def compBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 * 3 ^ (m + 1) * compBound m

lemma compBound_pos (m : ℕ) : 1 ≤ compBound m := by
  induction m with
  | zero => simp [compBound]
  | succ m ih =>
    have h1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    simp only [compBound]
    nlinarith

lemma mod_compress_nps {β : Type} {z' : List β} {L_per R_per ξ₀ : ℕ}
    (hL : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hmin : ξ₀ = Nat.find (exists_period_self (show listSlice z' L_per (R_per + 1) ≠ [] by
      rw [← List.length_pos_iff_ne_nil, listSlice_length _ (by omega) (by omega)]; omega))) :
    ∀ m A B (D : Finset ℕ),
      L_per ≤ A → A ≤ B → B ≤ R_per →
      IsNPSIn z' A B m D →
      ∃ F : Finset (Finset ℕ), F.card ≤ compBound m ∧
        (∀ E ∈ F, ∃ u v, L_per ≤ u ∧ u ≤ v ∧ v ≤ R_per ∧ v < u + ξ₀ ∧ IsNPSIn z' u v m E) ∧
        (∀ x ∈ D, ∃ E ∈ F, ∃ y ∈ E, x % ξ₀ = y % ξ₀) := by
  let W := listSlice z' L_per (R_per + 1)
  have hW : W ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, listSlice_length _ (by omega) (by omega)]; omega
  have hper₀ : HasPeriod W ξ₀ := by rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  have hmin₀ : ∀ d < ξ₀, ¬ HasPeriod W d := by rw [hmin]; exact fun d hd => Nat.find_min (exists_period_self hW) hd
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  intro m
  induction m with
  | zero =>
    intro A B D hLA hAB hBR hD
    by_cases hne : D.Nonempty
    · let x := D.min' hne
      have hxD : x ∈ D := Finset.min'_mem D hne
      have hxb := hD.1 x hxD
      have hD_eq : D = {x} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hyx
          have hcard : 2 ≤ D.card := Finset.one_lt_card.mpr ⟨x, hxD, y, hy, Ne.symm hyx⟩
          have := hD.2
          omega
        · rintro rfl; exact hxD
      refine ⟨{{x}}, by simp [compBound], ?_, ?_⟩
      · intro E hE
        simp only [Finset.mem_singleton] at hE
        subst hE
        exact ⟨x, x, by omega, le_rfl, by omega, by omega, ⟨fun z hz => by simp at hz; omega, by simp⟩⟩
      · intro y hy
        rw [hD_eq, Finset.mem_singleton] at hy
        subst hy
        exact ⟨{x}, Finset.mem_singleton_self _, x, Finset.mem_singleton_self _, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp [compBound], by simp, by simp⟩
  | succ m ih =>
    intro A B D hLA hAB hBR hD
    by_cases hne : D.Nonempty
    · rcases hD.2 hne with ⟨ξ₁, L₁, R₁, L₀, R₀, D₀, hξ₁, hAL1, hL1R1, hR1B, hL1L0, hL0R0, hR0R1, hR0_xi1,
        hper₁, hD_LR, hD0, hmod₁⟩
      by_cases hshort : R₁ + 1 < L₁ + ξ₁ + ξ₀
      · by_cases hlt_xi : ξ₁ < ξ₀
        · let D₁ := D.filter (fun x => x < L₁ + ξ₀)
          let D₂ := D.filter (fun x => L₁ + ξ₀ ≤ x)
          have loc_piece : ∀ (S : Finset ℕ), S ⊆ D → (∀ x y, x ∈ S → y ∈ S → y < x + ξ₀) →
              ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) ∧
                (∀ E ∈ F, ∃ u v, L_per ≤ u ∧ u ≤ v ∧ v ≤ R_per ∧ v < u + ξ₀ ∧
                  IsNPSIn z' u v (m + 1) E) ∧
                S ⊆ F.biUnion id := by
            intro S hSD hS_diam
            by_cases hSne : S.Nonempty
            · let u := S.min' hSne
              let v := S.max' hSne
              have hu_mem := Finset.min'_mem S hSne
              have hv_mem := Finset.max'_mem S hSne
              have huv : u ≤ v := Finset.min'_le S v hv_mem
              have hu_b := hD_LR u (hSD hu_mem)
              have hv_b := hD_LR v (hSD hv_mem)
              have hS_nps : IsNPSIn z' A B (m + 1) S := isNPSIn_subset hSD hD
              rcases isNPSIn_localize (m + 1) A B u v S (by omega) huv (by omega) (by omega) hS_nps
                (fun x hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩) with
                ⟨F, hF_card, hF_nps, hF_sub⟩
              refine ⟨F, hF_card, ?_, hF_sub⟩
              intro E hE
              exact ⟨u, v, by omega, huv, by omega, hS_diam u v hu_mem hv_mem, hF_nps E hE⟩
            · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
              exact ⟨∅, by simp, by simp, by simp⟩
          rcases loc_piece D₁ (Finset.filter_subset _ _) (fun x y hx hy => by
            have hxD := hD_LR x (Finset.mem_filter.mp hx).1
            have hy1 := (Finset.mem_filter.mp hy).2
            omega) with ⟨F₁, hF1_card, hF1_nps, hF1_sub⟩
          rcases loc_piece D₂ (Finset.filter_subset _ _) (fun x y hx hy => by
            have hyD := hD_LR y (Finset.mem_filter.mp hy).1
            have hx2 := (Finset.mem_filter.mp hx).2
            omega) with ⟨F₂, hF2_card, hF2_nps, hF2_sub⟩
          refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
          · have h1 := Finset.card_union_le F₁ F₂
            have hc := compBound_pos m
            simp only [compBound]
            nlinarith
          · intro E hE
            rcases Finset.mem_union.mp hE with hE | hE
            · exact hF1_nps E hE
            · exact hF2_nps E hE
          · intro x hx
            by_cases hx1 : x < L₁ + ξ₀
            · have hxD1 : x ∈ D₁ := Finset.mem_filter.mpr ⟨hx, hx1⟩
              rcases Finset.mem_biUnion.mp (hF1_sub hxD1) with ⟨E, hEF, hxE⟩
              exact ⟨E, Finset.mem_union_left _ hEF, x, hxE, rfl⟩
            · have hxD2 : x ∈ D₂ := Finset.mem_filter.mpr ⟨hx, by omega⟩
              rcases Finset.mem_biUnion.mp (hF2_sub hxD2) with ⟨E, hEF, hxE⟩
              exact ⟨E, Finset.mem_union_right _ hEF, x, hxE, rfl⟩
        · have hge_xi : ξ₀ ≤ ξ₁ := Nat.le_of_not_lt hlt_xi
          let S₁ := D.filter (fun x => x < L₁ + ξ₁)
          let S₂ := D.filter (fun x => L₁ + ξ₁ ≤ x)
          have cover_win : ∀ (S : Finset ℕ), S ⊆ D → (∀ x y, x ∈ S → y ∈ S → y < x + ξ₁) →
              ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) * compBound m ∧
                (∀ E ∈ F, ∃ u v, L_per ≤ u ∧ u ≤ v ∧ v ≤ R_per ∧ v < u + ξ₀ ∧
                  IsNPSIn z' u v (m + 1) E) ∧
                (∀ x ∈ S, ∃ E ∈ F, ∃ y ∈ E, x % ξ₀ = y % ξ₀) := by
            intro S hSD hS_diam
            by_cases hSne : S.Nonempty
            · let a := S.min' hSne
              let b := S.max' hSne
              have ha_mem := Finset.min'_mem S hSne
              have hb_mem := Finset.max'_mem S hSne
              have hab : a ≤ b := Finset.min'_le S b hb_mem
              have ha_LR := hD_LR a (hSD ha_mem)
              have hb_LR := hD_LR b (hSD hb_mem)
              have ih_loc : ∀ A₁ B₁ A₂ B₂ (E : Finset ℕ),
                  A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
                  IsNPSIn z' A₁ B₁ m E → (∀ x ∈ E, A₂ ≤ x ∧ x ≤ B₂) →
                  ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
                    (∀ E' ∈ F, IsNPSIn z' A₂ B₂ m E') ∧ E ⊆ F.biUnion id :=
                fun A₁ B₁ A₂ B₂ E h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ E h1 h2 h3 h4 h5 h6
              rcases shift_cover_window ih_loc hξ₁ hL1L0 hL0R0 hR0R1 (by omega) hR0_xi1 hper₁ hD0
                ha_LR.1 hab hb_LR.2 (hS_diam a b ha_mem hb_mem)
                (fun x hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩)
                (fun x hx => hmod₁ x (hSD hx)) with ⟨G_set, hG_card, hG_nps, hG_sub⟩
              choose F_G hFG_card hFG_nps hFG_mod using fun (G : Finset ℕ) (hG : G ∈ G_set) =>
                ih a b G (by omega) hab (by omega) (hG_nps G hG)
              let F_all : Finset (Finset ℕ) := G_set.attach.biUnion (fun ⟨G, hG⟩ => F_G G hG)
              refine ⟨F_all, ?_, ?_, ?_⟩
              · calc F_all.card ≤ ∑ x ∈ G_set.attach, (F_G x.1 x.2).card := Finset.card_biUnion_le
                  _ ≤ ∑ _x ∈ G_set.attach, compBound m := Finset.sum_le_sum fun x _ => hFG_card x.1 x.2
                  _ = G_set.card * compBound m := by simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
                  _ ≤ 3 ^ (m + 1) * compBound m := Nat.mul_le_mul_right _ hG_card
              · intro E hE
                simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE
                rcases hE with ⟨G, hGG, hEG⟩
                rcases hFG_nps G hGG E hEG with ⟨u, v, hu, huv, hv, hv_xi, hE_nps⟩
                exact ⟨u, v, hu, huv, hv, hv_xi, isNPSIn_succ huv hE_nps⟩
              · intro x hx
                rcases Finset.mem_biUnion.mp (hG_sub hx) with ⟨G, hGG, hxG⟩
                rcases hFG_mod G hGG x hxG with ⟨E, hEG, y, hyE, hxy⟩
                refine ⟨E, ?_, y, hyE, hxy⟩
                simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
                exact ⟨G, hGG, hEG⟩
            · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
              exact ⟨∅, by simp, by simp, by simp⟩
          rcases cover_win S₁ (Finset.filter_subset _ _) (fun x y hx hy => by
            have hxD := hD_LR x (Finset.mem_filter.mp hx).1
            have hy1 := (Finset.mem_filter.mp hy).2
            omega) with ⟨F₁, hF1_card, hF1_nps, hF1_mod⟩
          rcases cover_win S₂ (Finset.filter_subset _ _) (fun x y hx hy => by
            have hyD := hD_LR y (Finset.mem_filter.mp hy).1
            have hx2 := (Finset.mem_filter.mp hx).2
            omega) with ⟨F₂, hF2_card, hF2_nps, hF2_mod⟩
          refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
          · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
              _ ≤ 3 ^ (m + 1) * compBound m + 3 ^ (m + 1) * compBound m :=
                  Nat.add_le_add hF1_card hF2_card
              _ = compBound (m + 1) := by simp only [compBound]; ring
          · intro E hE
            rcases Finset.mem_union.mp hE with hE | hE
            · exact hF1_nps E hE
            · exact hF2_nps E hE
          · intro x hx
            by_cases hx1 : x < L₁ + ξ₁
            · rcases hF1_mod x (Finset.mem_filter.mpr ⟨hx, hx1⟩) with ⟨E, hEF, y, hyE, hxy⟩
              exact ⟨E, Finset.mem_union_left _ hEF, y, hyE, hxy⟩
            · rcases hF2_mod x (Finset.mem_filter.mpr ⟨hx, by omega⟩) with ⟨E, hEF, y, hyE, hxy⟩
              exact ⟨E, Finset.mem_union_right _ hEF, y, hyE, hxy⟩
      · have hlong : L₁ + ξ₁ + ξ₀ ≤ R₁ + 1 := Nat.le_of_not_lt hshort
        have hslice_LR : listSlice z' L₁ (R₁ + 1) =
            listSlice W (L₁ - L_per) (R₁ + 1 - L_per) := by
          simp only [W]
          rw [listSlice_listSlice _ (by omega) (by omega)]
          congr 1 <;> omega
        have hper_W1 : HasPeriod (listSlice z' L₁ (R₁ + 1)) ξ₀ := by
          rw [hslice_LR]; exact hasPeriod_listSlice hper₀
        have hfw := fine_wilf hper₁ hper_W1 (by
          rw [listSlice_length _ (by omega) (by omega)]
          have : 1 ≤ Nat.gcd ξ₁ ξ₀ := Nat.gcd_pos_of_pos_right ξ₁ hξ₀_pos
          omega)
        set g := Nat.gcd ξ₁ ξ₀
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right ξ₁ hξ₀_pos
        have hg_dvd0 : g ∣ ξ₀ := Nat.gcd_dvd_right ξ₁ ξ₀
        have hg_dvd1 : g ∣ ξ₁ := Nat.gcd_dvd_left ξ₁ ξ₀
        have hW_g : HasPeriod W g := by
          have hsub_len : (L₁ - L_per) + ξ₀ ≤ R₁ + 1 - L_per := by omega
          have hW_len : R₁ + 1 - L_per ≤ W.length := by
            rw [listSlice_length _ (by omega) (by omega)]; omega
          exact hasPeriod_of_subslice_dvd hper₀ hg_pos hg_dvd0 hsub_len hW_len
            (by rw [← hslice_LR]; exact hfw)
        have hle_g : ξ₀ ≤ g := by
          by_contra hlt
          exact hmin₀ g (Nat.lt_of_not_le hlt) hW_g
        have hg_eq : g = ξ₀ := by
          rcases hg_dvd0 with ⟨c, hc⟩
          have : c = 1 := by nlinarith
          subst this; omega
        have hdvd : ξ₀ ∣ ξ₁ := hg_eq ▸ hg_dvd1
        rcases ih L₀ R₀ D₀ (by omega) hL0R0 (by omega) hD0 with ⟨F, hF_card, hF_nps, hF_mod⟩
        refine ⟨F, ?_, ?_, ?_⟩
        · have h1 : 1 ≤ 2 * 3 ^ (m + 1) := by
            have := Nat.one_le_pow (m + 1) 3 (by omega)
            omega
          simp only [compBound]
          nlinarith
        · intro E hE
          rcases hF_nps E hE with ⟨u, v, hu, huv, hv, hv_xi, hE_nps⟩
          exact ⟨u, v, hu, huv, hv, hv_xi, isNPSIn_succ huv hE_nps⟩
        · intro x hx
          rcases hmod₁ x hx with ⟨y, hyD0, hxy1⟩
          rcases hF_mod y hyD0 with ⟨E, hEF, z, hzE, hyz0⟩
          have hxy0 : x % ξ₀ = y % ξ₀ := by
            rw [← Nat.mod_mod_of_dvd x hdvd, hxy1, Nat.mod_mod_of_dvd y hdvd]
          exact ⟨E, hEF, z, hzE, hxy0.trans hyz0⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp [compBound], by simp, by simp⟩

def palCoverBound (h : ℕ) : ℕ → ℕ
  | 0 => h
  | m + 1 =>
      compBound m * (1 + 3 * 3 ^ (m + 1) * palCoverBound h m +
        2 * 3 ^ (m + 1) * palCoverBound h m + 3 ^ (m + 1) +
        h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * palCoverBound h m)) +
      3 * 3 ^ (m + 1) * palCoverBound h m

lemma nps_palStep_cover_zero {α : Type} (z' : List (Option α)) (h : ℕ)
    (hz'_lo : ∀ i j, i < j → j ≤ z'.length → lowOrderCount (listSlice z' i j) ≤ h)
    (D : Finset ℕ) (hD : IsNPS z' 0 D) :
    ∃ F : Finset (Finset ℕ), F.card ≤ h ∧
      (∀ E ∈ F, IsNPS z' 1 E) ∧ PalStep z' D ⊆ F.biUnion id := by
  by_cases hne : D.Nonempty
  · let n := D.min' hne
    have hn_mem : n ∈ D := Finset.min'_mem D hne
    have hn_lt : n < z'.length := Finset.mem_range.mp (hD.1 hn_mem)
    have hD_eq : D = {n} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxn
        have := Finset.one_lt_card.mpr ⟨n, hn_mem, x, hx, Ne.symm hxn⟩
        have := hD.2.2
        omega
      · rintro rfl; exact hn_mem
    let w := listSlice z' n z'.length
    have hw_len : w.length = z'.length - n := listSlice_length _ (by omega) le_rfl
    have hw_count : lowOrderCount w ≤ h := hz'_lo n z'.length hn_lt le_rfl
    let mkE : ℕ → Finset ℕ := fun L' =>
      if hL' : L' ∈ lowOrderLengths w then
        let hne_wL : w.take L' ≠ [] := by
          have hL1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).1
          have hL2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).2
          rw [← List.length_pos_iff_ne_nil, List.length_take]
          omega
        let d := Nat.find (exists_period_self hne_wL)
        (PalStep z' D).filter (fun n' =>
          n + L' ≤ n' + 1 ∧ HasPeriod (listSlice z' n (n' + 1)) d ∧ (n' + 1 - n) % d = L' % d)
      else ∅
    let F := (lowOrderLengths w).image mkE
    refine ⟨F, Finset.card_image_le.trans hw_count, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_image.mp hE with ⟨L', hL', rfl⟩
      simp only [mkE, dif_pos hL']
      set hne_wL : w.take L' ≠ [] := by
        have hL1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).1
        have hL2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).2
        rw [← List.length_pos_iff_ne_nil, List.length_take]
        omega
      set d := Nat.find (exists_period_self hne_wL)
      have hd_pos : 0 < d := (Nat.find_spec (exists_period_self hne_wL)).1
      let E' := (PalStep z' D).filter (fun n' =>
        n + L' ≤ n' + 1 ∧ HasPeriod (listSlice z' n (n' + 1)) d ∧ (n' + 1 - n) % d = L' % d)
      refine ⟨(fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1),
        fun x hx => ⟨Nat.zero_le x, by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; omega⟩,
        fun hEne => ?_⟩
      let n'_max := E'.max' hEne
      let n'_min := E'.min' hEne
      have hmax_mem : n'_max ∈ E' := Finset.max'_mem E' hEne
      have hmin_mem : n'_min ∈ E' := Finset.min'_mem E' hEne
      have hmax_step := Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1
      have hmin_step := Finset.mem_filter.mp (Finset.mem_filter.mp hmin_mem).1
      have hmax_lt : n'_max < z'.length := Finset.mem_range.mp hmax_step.1
      have hmin_lt : n'_min < z'.length := Finset.mem_range.mp hmin_step.1
      rcases hmax_step.2 with ⟨n₁, hn1D, hnn1, _⟩
      rcases hmin_step.2 with ⟨n₂, hn2D, hnn2, _⟩
      rw [hD_eq, Finset.mem_singleton] at hn1D hn2D
      subst hn1D hn2D
      have hmax_spec := (Finset.mem_filter.mp hmax_mem).2
      have hmin_spec := (Finset.mem_filter.mp hmin_mem).2
      have hminmax : n'_min ≤ n'_max := Finset.min'_le E' n'_max hmax_mem
      refine ⟨d, n, n'_max, n'_min, n'_min, {n'_min}, hd_pos, Nat.zero_le n, by omega,
        by omega, by omega, le_rfl, hminmax, by omega, hmax_spec.2.1, ?_,
        ⟨fun y hy => by simp at hy; omega, by simp⟩, ?_⟩
      · intro x hx
        have hx_step := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        rcases hx_step.2 with ⟨nx, hnxD, hnx_lt, _⟩
        rw [hD_eq, Finset.mem_singleton] at hnxD
        subst hnxD
        exact ⟨le_of_lt hnx_lt, Finset.le_max' E' x hx⟩
      · intro x hx
        have hx_step := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
        rcases hx_step.2 with ⟨nx, hnxD, hnx_lt, _⟩
        rw [hD_eq, Finset.mem_singleton] at hnxD
        subst hnxD
        have hx_spec := (Finset.mem_filter.mp hx).2
        refine ⟨n'_min, Finset.mem_singleton_self n'_min, ?_⟩
        have hmod1 : x + 1 - n ≡ n'_min + 1 - n [MOD d] := hx_spec.2.2.trans hmin_spec.2.2.symm
        have hmod2 : x + 1 - n + n ≡ n'_min + 1 - n + n [MOD d] := hmod1.add_right n
        have h1 : x + 1 - n + n = x + 1 := by omega
        have h2 : n'_min + 1 - n + n = n'_min + 1 := by omega
        rw [h1, h2] at hmod2
        exact Nat.ModEq.add_right_cancel' 1 hmod2
    · intro n' hn'
      have hn'_step := Finset.mem_filter.mp hn'
      have hn'_lt : n' < z'.length := Finset.mem_range.mp hn'_step.1
      rcases hn'_step.2 with ⟨nx, hnxD, hnx_lt, _, _, hpal⟩
      rw [hD_eq, Finset.mem_singleton] at hnxD
      subst hnxD
      let q := listSlice z' n (n' + 1)
      have hq_len : q.length = n' + 1 - n := listSlice_length _ (by omega) (by omega)
      have hq_ne : q ≠ [] := by rw [← List.length_pos_iff_ne_nil, hq_len]; omega
      rcases lowOrder_reduction_mod q.length q le_rfl hq_ne hpal with
        ⟨L', hL'_mem, hL'_le, hL'_mod, hne_q, hL'_d⟩
      have hq_take_w : ∀ k, k ≤ n' + 1 - n → q.take k = w.take k := by
        intro k hk
        simp only [q, w, listSlice, List.take_take]
        congr 1; omega
      have hL'_w : L' ∈ lowOrderLengths w := by
        simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc] at hL'_mem ⊢
        refine ⟨⟨hL'_mem.1.1, by rw [hw_len]; rw [hq_len] at hL'_mem; omega⟩, ?_⟩
        rw [← hq_take_w L' (by rw [hq_len] at hL'_le; exact hL'_le)]
        exact hL'_mem.2
      have htake_eq : w.take L' = q.take L' := (hq_take_w L' (by rw [hq_len] at hL'_le; exact hL'_le)).symm
      have hne_wL : w.take L' ≠ [] := by rwa [htake_eq]
      have hd_eq : Nat.find (exists_period_self hne_wL) = Nat.find (exists_period_self hq_ne) := by
        rw [← hL'_d]
        apply le_antisymm
        · have hspec : HasPeriod (q.take L') (Nat.find (exists_period_self hne_q)) :=
            Nat.find_spec (exists_period_self hne_q)
          have hspec' : HasPeriod (w.take L') (Nat.find (exists_period_self hne_q)) := by
            simpa only [htake_eq] using hspec
          exact Nat.find_le hspec'
        · have hspec : HasPeriod (w.take L') (Nat.find (exists_period_self hne_wL)) :=
            Nat.find_spec (exists_period_self hne_wL)
          have hspec' : HasPeriod (q.take L') (Nat.find (exists_period_self hne_wL)) := by
            simpa only [htake_eq] using hspec
          exact Nat.find_le hspec'
      refine Finset.mem_biUnion.mpr ⟨mkE L', Finset.mem_image_of_mem mkE hL'_w, ?_⟩
      simp only [mkE, dif_pos hL'_w]
      exact Finset.mem_filter.mpr ⟨hn', by rw [hq_len] at hL'_le; omega,
        by rw [hd_eq]; exact Nat.find_spec (exists_period_self hq_ne),
        by rw [hd_eq, ← hq_len]; exact hL'_mod⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
    simp [PalStep] at hx

lemma nps_palStep_case1 {β : Type} {z' : List β} {m L_per R_per ξ₀ u v : ℕ}
    {E D_E : Finset ℕ}
    (hLR : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hW : listSlice z' L_per (R_per + 1) ≠ [])
    (hmin : ξ₀ = Nat.find (exists_period_self hW))
    (_h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hLu : L_per ≤ u) (huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀) :
    let S₁ := (Finset.range z'.length).filter (fun n' =>
      n' ≤ R_per ∧ ∃ n ∈ D_E, n + ξ₀ ≤ n' ∧ IsPal (listSlice z' n (n' + 1)))
    ∃ F : Finset (Finset ℕ), F.card ≤ 1 ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ S₁ ⊆ F.biUnion id := by
  intro S₁
  have hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀ := by
    rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  by_cases hSne : S₁.Nonempty
  · rcases hSne with ⟨n'₁, hn'₁⟩
    have hn'₁_f := Finset.mem_filter.mp hn'₁
    have hn'₁_R : n'₁ ≤ R_per := hn'₁_f.2.1
    rcases hn'₁_f.2.2 with ⟨n₁, hn₁D, hn₁_xi, hpal₁⟩
    have hn₁_b := hDE_b n₁ hn₁D
    let c := (n₁ + n'₁) % ξ₀
    have hc_all : ∀ n' ∈ S₁, ∀ n ∈ D_E, n + ξ₀ ≤ n' →
        IsPal (listSlice z' n (n' + 1)) → (n + n') % ξ₀ = c := by
      intro n' hn' n hnD hn_xi hpal
      have hn'_R := (Finset.mem_filter.mp hn').2.1
      have hn_b := hDE_b n hnD
      exact unique_pal_sum_mod_minPer hLR hRz hW hmin hn_b.1 (by omega) hn'_R (by omega)
        hn₁_b.1 (by omega) hn'₁_R (by omega) hpal hpal₁
    rcases exists_mod_witness_in_range (n := c) (a := L_per + (R_per - ξ₀ + 1)) hξ₀_pos with
      ⟨r, hr, hmod_r⟩
    let R_pal := R_per - ξ₀ + 1 + r
    have hR_pal_b : L_per + 2 * ξ₀ ≤ R_pal + 1 ∧ R_pal ≤ R_per := ⟨by omega, by omega⟩
    have hmod_pal : (L_per + R_pal) % ξ₀ = c := by
      have heq : L_per + R_pal = L_per + (R_per - ξ₀ + 1) + r := by omega
      rw [heq, hmod_r]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ hξ₀_pos)
    have hpal_big : IsPal (listSlice z' L_per (R_pal + 1)) :=
      pal_of_sum_mod_period hper₀ hRz hn₁_b.1 (by omega) hn'₁_R (by omega) hpal₁
        le_rfl (by omega) hR_pal_b.2 hmod_pal
    rcases exists_mod_witness_in_range (n := u) (a := L_per) hξ₀_pos with ⟨r₁, hr₁, hmod_u⟩
    let u₁ := L_per + r₁
    let v₁ := u₁ + (v - u)
    have hu1_b : L_per ≤ u₁ ∧ u₁ ≤ v₁ ∧ v₁ ≤ R_pal := ⟨by omega, by omega, by omega⟩
    have hslice_uv : listSlice z' u (v + 1) = listSlice z' u₁ (v₁ + 1) := by
      have h1 : v + 1 = u + (v - u + 1) := by omega
      have h2 : v₁ + 1 = u₁ + (v - u + 1) := by omega
      rw [h1, h2]
      exact listSlice_eq_of_period hper₀ hRz hLu (by omega) hu1_b.1 (by omega) hmod_u.symm
    let E₁ := E.image (fun y => y - u + u₁)
    have hE1 : IsNPSIn z' u₁ v₁ m E₁ :=
      isNPSIn_translate m u v u₁ v₁ E huv (by omega) hu1_b.2.1 (by omega) (by omega) hslice_uv hE
    let u' := L_per + R_pal - v₁
    let v' := L_per + R_pal - u₁
    have hu'_b : L_per ≤ u' ∧ u' ≤ v' ∧ v' ≤ R_per ∧ v' < u' + ξ₀ :=
      ⟨by omega, by omega, by omega, by omega⟩
    have hrev_uv : listSlice z' u' (v' + 1) = (listSlice z' u₁ (v₁ + 1)).reverse := by
      have h1 : L_per + R_pal - u₁ + 1 = v' + 1 := rfl
      rw [← h1]
      exact listSlice_reverse_of_pal hpal_big hu1_b.1 hu1_b.2.1 hu1_b.2.2 (by omega)
    let E' := E₁.image (fun y => L_per + R_pal - y)
    have hE' : IsNPSIn z' u' v' m E' := by
      have hrev := isNPSIn_reverse m u₁ v₁ u' v' E₁ hu1_b.2.1 (by omega) hu'_b.2.1 (by omega)
        (by omega) hrev_uv hE1
      have hEq : E₁.image (fun y => u' + v₁ - y) = E' := by
        ext z
        simp only [E', Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy_b : u₁ ≤ y ∧ y ≤ v₁ := by
            cases m with
            | zero => exact hE1.1 y hy
            | succ m => exact hE1.1 y hy
          exact ⟨y, hy, by omega⟩
        · rintro ⟨y, hy, rfl⟩
          have hy_b : u₁ ≤ y ∧ y ≤ v₁ := by
            cases m with
            | zero => exact hE1.1 y hy
            | succ m => exact hE1.1 y hy
          exact ⟨y, hy, by omega⟩
      rwa [hEq] at hrev
    have hS1_nps1 : IsNPSIn z' 0 (z'.length - 1) (m + 1) S₁ := by
      refine ⟨fun x hx => ⟨Nat.zero_le x, by have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega⟩,
        fun _hne => ?_⟩
      refine ⟨ξ₀, L_per, R_per, u', v', E', hξ₀_pos, Nat.zero_le L_per, hLR, by omega,
        hu'_b.1, hu'_b.2.1, hu'_b.2.2.1, hu'_b.2.2.2, hper₀, ?_, hE', ?_⟩
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        rcases hxf.2.2 with ⟨n, hnD, hn_xi, _⟩
        have := hDE_b n hnD
        omega
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        rcases hxf.2.2 with ⟨n, hnD, hn_xi, hpal⟩
        have hnx_c := hc_all x hx n hnD hn_xi hpal
        rcases hDE_mod n hnD with ⟨y, hyE, hny_mod⟩
        have hy_b : u ≤ y ∧ y ≤ v := by
          cases m with
          | zero => exact hE.1 y hyE
          | succ m => exact hE.1 y hyE
        let y₁ := y - u + u₁
        have hy1_mem : y₁ ∈ E₁ := Finset.mem_image_of_mem _ hyE
        have hy1_mod : y₁ % ξ₀ = n % ξ₀ := by
          have hstep : y - u + u₁ ≡ y - u + u [MOD ξ₀] := Nat.ModEq.add_left (y - u) hmod_u
          have hsum : y - u + u = y := by omega
          have h1 : y₁ % ξ₀ = y % ξ₀ := by simpa [y₁, hsum, Nat.ModEq] using hstep
          exact h1.trans hny_mod.symm
        refine ⟨L_per + R_pal - y₁, Finset.mem_image_of_mem _ hy1_mem, ?_⟩
        have hstep : x + n ≡ (L_per + R_pal - y₁) + n [MOD ξ₀] := by
          have hy1_le : y₁ ≤ L_per + R_pal := by dsimp only [y₁]; omega
          calc x + n = n + x := by ring
            _ ≡ c [MOD ξ₀] := hnx_c.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hξ₀_pos)).symm
            _ = (L_per + R_pal) % ξ₀ := hmod_pal.symm
            _ ≡ L_per + R_pal [MOD ξ₀] := Nat.mod_modEq _ ξ₀
            _ = (L_per + R_pal - y₁) + y₁ := by omega
            _ ≡ (L_per + R_pal - y₁) + n [MOD ξ₀] := Nat.ModEq.add_left _ hy1_mod
        exact (Nat.ModEq.add_right_cancel' n hstep)
    refine ⟨{S₁}, by simp, ?_, ?_⟩
    · intro E_out hE_out
      simp only [Finset.mem_singleton] at hE_out
      subst hE_out
      exact ⟨fun x hx => (Finset.mem_filter.mp hx).1, isNPSIn_succ (by omega) hS1_nps1⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨S₁, Finset.mem_singleton_self S₁, hx⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp

lemma nps_palStep_case2 {α : Type} {z' : List (Option α)} {m L_per R_per ξ₀ u v B_m : ℕ}
    {E D_E : Finset ℕ}
    (hLR : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀)
    (h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hLu : L_per ≤ u) (huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀)
    (ih : ∀ C, IsNPS z' m C → ∃ F : Finset (Finset ℕ), F.card ≤ B_m ∧
      (∀ G ∈ F, IsNPS z' (m + 1) G) ∧ PalStep z' C ⊆ F.biUnion id) :
    let S₂ := (Finset.range z'.length).filter (fun n' =>
      n' ≤ R_per ∧ ∃ n ∈ D_E, n < n' ∧ n' < n + ξ₀ ∧
        z'[n]? = some none ∧ z'[n']? = some none ∧ IsPal (listSlice z' n (n' + 1)))
    ∃ F : Finset (Finset ℕ), F.card ≤ 3 * 3 ^ (m + 1) * B_m ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ S₂ ⊆ F.biUnion id := by
  intro S₂
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  rcases exists_mod_witness_in_range (n := u) (a := L_per) hξ₀_pos with ⟨r₁, hr₁, hmod_u⟩
  let u₁ := L_per + r₁
  let v₁ := u₁ + (v - u)
  have hu1_b : L_per ≤ u₁ ∧ u₁ ≤ v₁ ∧ v₁ < L_per + 2 * ξ₀ ∧ v₁ ≤ R_per :=
    ⟨by omega, by omega, by omega, by omega⟩
  have hslice_uv : listSlice z' u (v + 1) = listSlice z' u₁ (v₁ + 1) := by
    have h1 : v + 1 = u + (v - u + 1) := by omega
    have h2 : v₁ + 1 = u₁ + (v - u + 1) := by omega
    rw [h1, h2]
    exact listSlice_eq_of_period hper₀ hRz hLu (by omega) hu1_b.1 (by omega) hmod_u.symm
  let E₁ := E.image (fun y => y - u + u₁)
  have hE1_in : IsNPSIn z' u₁ v₁ m E₁ :=
    isNPSIn_translate m u v u₁ v₁ E huv (by omega) hu1_b.2.1 (by omega) (by omega) hslice_uv hE
  have hE1_nps : IsNPS z' m E₁ := by
    refine ⟨fun y hy => ?_, isNPSIn_widen (by omega) (by omega) hE1_in⟩
    have hyb : u₁ ≤ y ∧ y ≤ v₁ := by
      cases m with
      | zero => exact hE1_in.1 y hy
      | succ m => exact hE1_in.1 y hy
    exact Finset.mem_range.mpr (by omega)
  rcases ih E₁ hE1_nps with ⟨F_G, hFG_card, hFG_nps, hFG_sub⟩
  let win : ℕ → Finset ℕ → Finset ℕ := fun k G =>
    G.filter (fun x => L_per + k * ξ₀ ≤ x ∧ x < L_per + (k + 1) * ξ₀)
  have loc_k : ∀ k < 3, ∀ G ∈ F_G,
      ∃ F' : Finset (Finset ℕ), F'.card ≤ 3 ^ (m + 1) ∧
        (∀ G' ∈ F', ∃ u' v', L_per ≤ u' ∧ u' ≤ v' ∧ v' ≤ R_per ∧ v' < u' + ξ₀ ∧
          IsNPSIn z' u' v' (m + 1) G') ∧
        win k G ⊆ F'.biUnion id := by
    intro k hk G hG
    let Wk := win k G
    by_cases hWne : Wk.Nonempty
    · let u' := Wk.min' hWne
      let v' := Wk.max' hWne
      have hu'_mem := Finset.min'_mem Wk hWne
      have hv'_mem := Finset.max'_mem Wk hWne
      have huv' : u' ≤ v' := Finset.min'_le Wk v' hv'_mem
      have hu'_f := (Finset.mem_filter.mp hu'_mem).2
      have hv'_f := (Finset.mem_filter.mp hv'_mem).2
      have hk_expand : (k + 1) * ξ₀ = k * ξ₀ + ξ₀ := by ring
      have hk_R : L_per + (k + 1) * ξ₀ ≤ R_per + 1 := by
        have : (k + 1) * ξ₀ ≤ 3 * ξ₀ := Nat.mul_le_mul_right ξ₀ (by omega)
        omega
      rw [hk_expand] at hu'_f hv'_f hk_R
      have hWk_sub : IsNPSIn z' 0 (z'.length - 1) (m + 1) Wk :=
        isNPSIn_subset (Finset.filter_subset _ _) (hFG_nps G hG).2
      rcases isNPSIn_localize (m + 1) 0 (z'.length - 1) u' v' Wk (Nat.zero_le u') huv' (by omega)
        (by omega) hWk_sub (fun x hx => ⟨Finset.min'_le Wk x hx, Finset.le_max' Wk x hx⟩) with
        ⟨F', hF'_card, hF'_nps, hF'_sub⟩
      refine ⟨F', hF'_card, fun G' hG' => ⟨u', v', by omega, huv', by omega, by omega, hF'_nps G' hG'⟩,
        hF'_sub⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      change Wk ⊆ (∅ : Finset (Finset ℕ)).biUnion id
      rw [Finset.not_nonempty_iff_eq_empty.mp hWne]
      simp
  let wrap : Finset ℕ → Finset ℕ := fun G' => S₂.filter (fun n' => ∃ y' ∈ G', n' % ξ₀ = y' % ξ₀)
  choose Fk hFk_card hFk_nps hFk_sub using fun (k : ℕ) (hk : k < 3) (G : Finset ℕ) (hG : G ∈ F_G) =>
    loc_k k hk G hG
  let allG' : Finset (Finset ℕ) :=
    (Finset.range 3).attach.biUnion (fun ⟨k, hk⟩ =>
      F_G.attach.biUnion (fun ⟨G, hG⟩ => Fk k (Finset.mem_range.mp hk) G hG))
  let F_out := allG'.image wrap
  refine ⟨F_out, ?_, ?_, ?_⟩
  · have h_all : allG'.card ≤ 3 * 3 ^ (m + 1) * B_m := by
      calc allG'.card
          ≤ ∑ x ∈ (Finset.range 3).attach, (F_G.attach.biUnion (fun ⟨G, hG⟩ =>
              Fk x.1 (Finset.mem_range.mp x.2) G hG)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ (Finset.range 3).attach, F_G.card * 3 ^ (m + 1) := by
            refine Finset.sum_le_sum fun ⟨k, hk⟩ _ => ?_
            calc (F_G.attach.biUnion (fun ⟨G, hG⟩ => Fk k (Finset.mem_range.mp hk) G hG)).card
                ≤ ∑ y ∈ F_G.attach, (Fk k (Finset.mem_range.mp hk) y.1 y.2).card :=
                    Finset.card_biUnion_le
              _ ≤ ∑ _y ∈ F_G.attach, 3 ^ (m + 1) :=
                  Finset.sum_le_sum fun ⟨G, hG⟩ _ => hFk_card k (Finset.mem_range.mp hk) G hG
              _ = F_G.card * 3 ^ (m + 1) := by simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
        _ = 3 * (F_G.card * 3 ^ (m + 1)) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * (B_m * 3 ^ (m + 1)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hFG_card)
        _ = 3 * 3 ^ (m + 1) * B_m := by ring
    exact Finset.card_image_le.trans h_all
  · intro E' hE'
    rcases Finset.mem_image.mp hE' with ⟨G', hG'_mem, rfl⟩
    simp only [allG', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hG'_mem
    rcases hG'_mem with ⟨k, hk, G, hGG, hG'_Fk⟩
    rcases hFk_nps k (Finset.mem_range.mp hk) G hGG G' hG'_Fk with
      ⟨u', v', hu', huv', hv', hv'_xi, hG'_nps⟩
    refine ⟨fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      fun x hx => ⟨Nat.zero_le x, by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        omega⟩,
      fun _hne => ?_⟩
    refine ⟨ξ₀, L_per, R_per, u', v', G', hξ₀_pos, Nat.zero_le L_per, hLR, by omega,
      hu', huv', hv', hv'_xi, hper₀, ?_, hG'_nps, ?_⟩
    · intro x hx
      have hxf := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      rcases hxf.2.2 with ⟨n, hnD, hnn', _⟩
      have := hDE_b n hnD
      exact ⟨by omega, hxf.2.1⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  · intro n' hn'
    have hn'f := Finset.mem_filter.mp hn'
    have hn'_lt : n' < z'.length := Finset.mem_range.mp hn'f.1
    have hn'_R : n' ≤ R_per := hn'f.2.1
    rcases hn'f.2.2 with ⟨n, hnD, hnn', hnn'_xi, hzn, hzn', hpal⟩
    have hn_b := hDE_b n hnD
    rcases hDE_mod n hnD with ⟨y, hyE, hny_mod⟩
    have hy_b : u ≤ y ∧ y ≤ v := by
      cases m with
      | zero => exact hE.1 y hyE
      | succ m => exact hE.1 y hyE
    let y₁ := y - u + u₁
    have hy1_mem : y₁ ∈ E₁ := Finset.mem_image_of_mem _ hyE
    have hy1_b : L_per ≤ y₁ ∧ y₁ < L_per + 2 * ξ₀ := ⟨by omega, by omega⟩
    have hy1_mod : y₁ % ξ₀ = n % ξ₀ := by
      have h1 : y₁ % ξ₀ = y % ξ₀ := by
        have hsum : y - u + u = y := by omega
        have hmod' : y - u + u₁ ≡ y - u + u [MOD ξ₀] := Nat.ModEq.add_left (y - u) hmod_u
        simpa [y₁, hsum, Nat.ModEq] using hmod'
      exact h1.trans hny_mod.symm
    let n'₁ := y₁ + (n' - n)
    have hn'1_b : y₁ < n'₁ ∧ n'₁ < L_per + 3 * ξ₀ ∧ n'₁ ≤ R_per := ⟨by omega, by omega, by omega⟩
    have hslice_n1 : listSlice z' n (n' + 1) = listSlice z' y₁ (n'₁ + 1) := by
      have h1 : n' + 1 = n + (n' - n + 1) := by omega
      have h2 : n'₁ + 1 = y₁ + (n' - n + 1) := by omega
      rw [h1, h2]
      exact listSlice_eq_of_period hper₀ hRz hn_b.1 (by omega) hy1_b.1 (by omega) hy1_mod.symm
    have hzy1 : z'[y₁]? = some none := by
      have hlen_n : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
        listSlice_length _ (by omega) (by omega)
      have hlen_y : (listSlice z' y₁ (n'₁ + 1)).length = n'₁ + 1 - y₁ :=
        listSlice_length _ (by omega) (by omega)
      have h0 : (listSlice z' n (n' + 1))[0]'(by rw [hlen_n]; omega) =
          (listSlice z' y₁ (n'₁ + 1))[0]'(by rw [hlen_y]; omega) := by
        have hc := congr_arg (fun l : List (Option α) => l[0]?) hslice_n1
        rw [List.getElem?_eq_getElem (by rw [hlen_n]; omega),
          List.getElem?_eq_getElem (by rw [hlen_y]; omega)] at hc
        exact Option.some.inj hc
      rw [listSlice_getElem _ (by rw [hlen_n]; omega) (by omega),
        listSlice_getElem _ (by rw [hlen_y]; omega) (by omega)] at h0
      rw [List.getElem?_eq_getElem (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at hzn
      have hzn' := Option.some.inj hzn
      congr 1
      calc z'[y₁]'(by omega) = z'[y₁ + 0]'(by omega) := rfl
        _ = z'[n + 0]'(by omega) := h0.symm
        _ = none := hzn'
    have hzn'1 : z'[n'₁]? = some none := by
      have hlen_n : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
        listSlice_length _ (by omega) (by omega)
      have hlen_y : (listSlice z' y₁ (n'₁ + 1)).length = n'₁ + 1 - y₁ :=
        listSlice_length _ (by omega) (by omega)
      have hk_n : n' - n < (listSlice z' n (n' + 1)).length := by rw [hlen_n]; omega
      have hk_y : n' - n < (listSlice z' y₁ (n'₁ + 1)).length := by rw [hlen_y]; omega
      have h0 : (listSlice z' n (n' + 1))[n' - n]'hk_n =
          (listSlice z' y₁ (n'₁ + 1))[n' - n]'hk_y := by
        have hc := congr_arg (fun l : List (Option α) => l[n' - n]?) hslice_n1
        rw [List.getElem?_eq_getElem hk_n, List.getElem?_eq_getElem hk_y] at hc
        exact Option.some.inj hc
      rw [listSlice_getElem _ hk_n (by omega), listSlice_getElem _ hk_y (by omega)] at h0
      rw [List.getElem?_eq_getElem (by omega)]
      rw [List.getElem?_eq_getElem (by omega)] at hzn'
      have hzn'_val := Option.some.inj hzn'
      congr 1
      calc z'[n'₁]'(by omega) = z'[y₁ + (n' - n)]'(by omega) :=
            list_getElem_congr (by omega) (by omega) (by omega)
        _ = z'[n + (n' - n)]'(by omega) := h0.symm
        _ = z'[n']'(by omega) := list_getElem_congr (by omega) (by omega) (by omega)
        _ = none := hzn'_val
    have hn'1_step : n'₁ ∈ PalStep z' E₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), y₁, hy1_mem, hn'1_b.1,
        hzy1, hzn'1, hslice_n1 ▸ hpal⟩
    rcases Finset.mem_biUnion.mp (hFG_sub hn'1_step) with ⟨G, hGG, hn'1_G⟩
    let k := (n'₁ - L_per) / ξ₀
    have hk_lt : k < 3 := by
      have h1 : n'₁ - L_per < ξ₀ * 3 := by dsimp only [n'₁, y₁]; omega
      exact Nat.div_lt_of_lt_mul h1
    have hn'1_win : n'₁ ∈ win k G := by
      refine Finset.mem_filter.mpr ⟨hn'1_G, ?_, ?_⟩
      · have hdm := Nat.div_mul_le_self (n'₁ - L_per) ξ₀
        have hge : L_per ≤ n'₁ := by dsimp only [n'₁]; omega
        dsimp only [k]
        omega
      · have hdm := Nat.div_add_mod (n'₁ - L_per) ξ₀
        have hml := Nat.mod_lt (n'₁ - L_per) hξ₀_pos
        have hlt_mul : n'₁ - L_per < ((n'₁ - L_per) / ξ₀ + 1) * ξ₀ := by
          rw [Nat.add_mul, one_mul, Nat.mul_comm ((n'₁ - L_per) / ξ₀) ξ₀]
          omega
        have hge : L_per ≤ n'₁ := by dsimp only [n'₁]; omega
        dsimp only [k]
        omega
    rcases Finset.mem_biUnion.mp (hFk_sub k hk_lt G hGG hn'1_win) with ⟨G', hG'_Fk, hn'1_G'⟩
    refine Finset.mem_biUnion.mpr ⟨wrap G', Finset.mem_image_of_mem wrap ?_,
      Finset.mem_filter.mpr ⟨hn', n'₁, hn'1_G', ?_⟩⟩
    · simp only [allG', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨k, Finset.mem_range.mpr hk_lt, G, hGG, hG'_Fk⟩
    · have hsum : n'₁ + n = n' + y₁ := by omega
      have hmod_step : n' + y₁ ≡ n'₁ + y₁ [MOD ξ₀] := by
        calc n' + y₁ = n'₁ + n := hsum.symm
          _ ≡ n'₁ + y₁ [MOD ξ₀] := Nat.ModEq.add_left n'₁ hy1_mod.symm
      exact (Nat.ModEq.add_right_cancel' y₁ hmod_step)

lemma nps_palStep_case3_near {α : Type} {z' : List (Option α)} {m L_per R_per ξ₀ u v B_m : ℕ}
    {E D_E : Finset ℕ}
    (hLR : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀)
    (_h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hLu : L_per ≤ u) (_huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀)
    (ih : ∀ C, IsNPS z' m C → ∃ F : Finset (Finset ℕ), F.card ≤ B_m ∧
      (∀ G ∈ F, IsNPS z' (m + 1) G) ∧ PalStep z' C ⊆ F.biUnion id) :
    let D_near := D_E.filter (fun n => R_per < n + 2 * ξ₀)
    ∃ F : Finset (Finset ℕ), F.card ≤ 2 * 3 ^ (m + 1) * B_m ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ PalStep z' D_near ⊆ F.biUnion id := by
  intro D_near
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  let D₁ := D_near.filter (fun n => n < R_per + 1 - ξ₀)
  let D₂ := D_near.filter (fun n => R_per + 1 - ξ₀ ≤ n)
  have ih_loc : ∀ A₁ B₁ A₂ B₂ (G : Finset ℕ),
      A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
      IsNPSIn z' A₁ B₁ m G → (∀ x ∈ G, A₂ ≤ x ∧ x ≤ B₂) →
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
        (∀ G' ∈ F, IsNPSIn z' A₂ B₂ m G') ∧ G ⊆ F.biUnion id :=
    fun A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6
  have cover_piece : ∀ (S : Finset ℕ), S ⊆ D_near → (∀ x y, x ∈ S → y ∈ S → y < x + ξ₀) →
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) * B_m ∧
        (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ PalStep z' S ⊆ F.biUnion id := by
    intro S hSD hS_diam
    by_cases hSne : S.Nonempty
    · let a := S.min' hSne
      let b := S.max' hSne
      have ha_mem := Finset.min'_mem S hSne
      have hb_mem := Finset.max'_mem S hSne
      have hab : a ≤ b := Finset.min'_le S b hb_mem
      have ha_b := hDE_b a (Finset.mem_filter.mp (hSD ha_mem)).1
      have hb_b := hDE_b b (Finset.mem_filter.mp (hSD hb_mem)).1
      rcases shift_cover_window ih_loc hξ₀_pos hLu _huv hvR hRz hv_xi hper₀ hE
        ha_b.1 hab hb_b.2 (hS_diam a b ha_mem hb_mem)
        (fun x hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩)
        (fun x hx => hDE_mod x (Finset.mem_filter.mp (hSD hx)).1) with
        ⟨G_set, hG_card, hG_nps, hG_sub⟩
      have hG_full : ∀ G ∈ G_set, IsNPS z' m G := by
        intro G hG
        refine ⟨fun x hx => ?_, isNPSIn_widen (Nat.zero_le a) (by omega) (hG_nps G hG)⟩
        have hxb : a ≤ x ∧ x ≤ b := by
          cases m with
          | zero => exact (hG_nps G hG).1 x hx
          | succ m => exact (hG_nps G hG).1 x hx
        exact Finset.mem_range.mpr (by omega)
      choose F_G hFG_card hFG_nps hFG_sub using fun (G : Finset ℕ) (hG : G ∈ G_set) =>
        ih G (hG_full G hG)
      let F_all := G_set.attach.biUnion (fun ⟨G, hG⟩ => F_G G hG)
      refine ⟨F_all, ?_, ?_, ?_⟩
      · calc F_all.card ≤ ∑ x ∈ G_set.attach, (F_G x.1 x.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ G_set.attach, B_m := Finset.sum_le_sum fun x _ => hFG_card x.1 x.2
          _ = G_set.card * B_m := by simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
          _ ≤ 3 ^ (m + 1) * B_m := Nat.mul_le_mul_right _ hG_card
      · intro E' hE'
        simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE'
        rcases hE' with ⟨G, hGG, hE'G⟩
        have h1 := hFG_nps G hGG E' hE'G
        exact ⟨h1.1, isNPSIn_succ (by omega) h1.2⟩
      · intro n' hn'
        have hn'f := Finset.mem_filter.mp hn'
        rcases hn'f.2 with ⟨n, hnS, hnn', hzn, hzn', hpal⟩
        rcases Finset.mem_biUnion.mp (hG_sub hnS) with ⟨G, hGG, hnG⟩
        have hn'_step : n' ∈ PalStep z' G :=
          Finset.mem_filter.mpr ⟨hn'f.1, n, hnG, hnn', hzn, hzn', hpal⟩
        rcases Finset.mem_biUnion.mp (hFG_sub G hGG hn'_step) with ⟨E', hE'G, hn'E'⟩
        refine Finset.mem_biUnion.mpr ⟨E', ?_, hn'E'⟩
        simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨G, hGG, hE'G⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
      simp [PalStep] at hx
  rcases cover_piece D₁ (Finset.filter_subset _ _) (fun x y hx hy => by
    have hx_near := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hy1 := (Finset.mem_filter.mp hy).2
    omega) with ⟨F₁, hF1_card, hF1_nps, hF1_sub⟩
  rcases cover_piece D₂ (Finset.filter_subset _ _) (fun x y hx hy => by
    have hy_b := hDE_b y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    have hx2 := (Finset.mem_filter.mp hx).2
    omega) with ⟨F₂, hF2_card, hF2_nps, hF2_sub⟩
  refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
  · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
      _ ≤ 3 ^ (m + 1) * B_m + 3 ^ (m + 1) * B_m := Nat.add_le_add hF1_card hF2_card
      _ = 2 * 3 ^ (m + 1) * B_m := by ring
  · intro E' hE'
    rcases Finset.mem_union.mp hE' with hE' | hE'
    · exact hF1_nps E' hE'
    · exact hF2_nps E' hE'
  · intro n' hn'
    have hn'f := Finset.mem_filter.mp hn'
    rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
    by_cases hn1 : n < R_per + 1 - ξ₀
    · have hn'_D1 : n' ∈ PalStep z' D₁ :=
        Finset.mem_filter.mpr ⟨hn'f.1, n, Finset.mem_filter.mpr ⟨hnD, hn1⟩, hnn', hzn, hzn', hpal⟩
      rcases Finset.mem_biUnion.mp (hF1_sub hn'_D1) with ⟨E', hE', hn'E'⟩
      exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ hE', hn'E'⟩
    · have hn'_D2 : n' ∈ PalStep z' D₂ :=
        Finset.mem_filter.mpr ⟨hn'f.1, n, Finset.mem_filter.mpr ⟨hnD, by omega⟩, hnn', hzn, hzn', hpal⟩
      rcases Finset.mem_biUnion.mp (hF2_sub hn'_D2) with ⟨E', hE', hn'E'⟩
      exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_right _ hE', hn'E'⟩

lemma nps_palStep_case3A2 {β : Type} {z' : List β} {m L_per R_per ξ₀ u v : ℕ}
    {E D_E : Finset ℕ}
    (hLR : L_per ≤ R_per) (hR_lt : R_per + 1 < z'.length)
    (hW : listSlice z' L_per (R_per + 1) ≠ [])
    (hmin : ξ₀ = Nat.find (exists_period_self hW))
    (_h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hnot : ¬ HasPeriod (listSlice z' L_per (R_per + 1 + 1)) ξ₀)
    (hLu : L_per ≤ u) (huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀) :
    let S₃ := (Finset.range z'.length).filter (fun n' =>
      R_per + 1 + ξ₀ ≤ n' ∧ ∃ n ∈ D_E, n + n' ≤ 2 * R_per + 1 ∧ IsPal (listSlice z' n (n' + 1)))
    ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ S₃ ⊆ F.biUnion id := by
  intro S₃
  have hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀ := by
    rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  have hbreak := max_prolongation_break hLR hR_lt hper₀ (dvd_refl ξ₀) hξ₀_pos hnot
  have ht_lower : ∀ n ∈ D_E, ∀ n' : ℕ, n' < z'.length →
      R_per + 1 + ξ₀ ≤ n' → n + n' ≤ 2 * R_per + 1 →
      IsPal (listSlice z' n (n' + 1)) →
      R_per < (n + n' - (R_per + 1)) + ξ₀ := by
    intro n hnD n' hn'z hn'_xi hnn' hpal
    have hn_b := hDE_b n hnD
    let t := n + n' - (R_per + 1)
    by_contra hle
    have ht_le : t + ξ₀ ≤ R_per := by omega
    have hn_le_t : n + ξ₀ ≤ t := by omega
    have hlen_pal : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
      listSlice_length _ (by omega) (by omega)
    have hrefl : ∀ x (hx1 : n ≤ x) (hx2 : x ≤ n'),
        z'[x]'(by omega) = z'[n + n' - x]'(by omega) := by
      intro x hx1 hx2
      have hidx : x - n < (listSlice z' n (n' + 1)).length := by rw [hlen_pal]; omega
      have hp := pal_getElem hpal hidx
      rw [listSlice_getElem _ hidx (by omega),
        listSlice_getElem _ (by rw [hlen_pal]; omega) (by omega)] at hp
      exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
        (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen_pal]; omega)))
    have h_R1 : z'[R_per + 1]'hR_lt = z'[t]'(by omega) := by
      have h1 := hrefl (R_per + 1) (by omega) (by omega)
      exact h1.trans (list_getElem_congr (by omega) (by omega) (by omega))
    have h_R2 : z'[R_per + 1 - ξ₀]'(by omega) = z'[t + ξ₀]'(by omega) := by
      have h1 := hrefl (R_per + 1 - ξ₀) (by omega) (by omega)
      exact h1.trans (list_getElem_congr (by omega) (by omega) (by omega))
    have h_per_t : z'[t]'(by omega) = z'[t + ξ₀]'(by omega) := by
      have hlenW : (listSlice z' L_per (R_per + 1)).length = R_per + 1 - L_per :=
        listSlice_length _ (by omega) (by omega)
      have hp := hper₀.2 (t - L_per) (by rw [hlenW]; omega)
      rw [listSlice_getElem _ (by rw [hlenW]; omega) (by omega),
        listSlice_getElem _ (by rw [hlenW]; omega) (by omega)] at hp
      exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
        (hp.trans (list_getElem_congr (by omega) (by omega) (by omega)))
    exact hbreak.2.2 (h_R2.trans (h_per_t.symm.trans h_R1.symm))
  by_cases hSne : S₃.Nonempty
  · let n'_max := S₃.max' hSne
    have hn'_max_mem := Finset.max'_mem S₃ hSne
    have hn'_max_f := Finset.mem_filter.mp hn'_max_mem
    have hn'_max_lt : n'_max < z'.length := Finset.mem_range.mp hn'_max_f.1
    have hn'_max_xi : R_per + 1 + ξ₀ ≤ n'_max := hn'_max_f.2.1
    rcases hn'_max_f.2.2 with ⟨n_max, hn_max_D, hmax_sum, hmax_pal⟩
    have hn_max_b := hDE_b n_max hn_max_D
    let t_max := n_max + n'_max - (R_per + 1)
    have ht_max_b : R_per + 1 - ξ₀ ≤ t_max ∧ t_max ≤ R_per ∧ n_max + ξ₀ ≤ t_max :=
      ⟨by have := ht_lower n_max hn_max_D n'_max hn'_max_lt hn'_max_xi hmax_sum hmax_pal; omega,
        by omega, by omega⟩
    have hrev_max : listSlice z' (R_per + 1) (n'_max + 1) =
        (listSlice z' n_max (t_max + 1)).reverse := by
      have h1 : n_max + n'_max - t_max = R_per + 1 := by omega
      have h2 : n_max + n'_max - n_max + 1 = n'_max + 1 := by omega
      rw [← h1, ← h2]
      exact listSlice_reverse_of_pal hmax_pal le_rfl (by omega) (by omega) hn'_max_lt
    have hper_right : HasPeriod (listSlice z' (R_per + 1) (n'_max + 1)) ξ₀ := by
      rw [hrev_max]
      refine hasPeriod_reverse ?_
      have hslice_sub : listSlice z' n_max (t_max + 1) =
          listSlice (listSlice z' L_per (R_per + 1)) (n_max - L_per) (t_max + 1 - L_per) := by
        rw [listSlice_listSlice _ (by omega) (by omega)]
        congr 1 <;> omega
      rw [hslice_sub]
      exact hasPeriod_listSlice hper₀
    have ht_eq_all : ∀ n' ∈ S₃, ∀ n ∈ D_E, n + n' ≤ 2 * R_per + 1 →
        IsPal (listSlice z' n (n' + 1)) →
        n + n' - (R_per + 1) = t_max := by
      intro n' hn' n hnD hsum hpal
      have hn'f := Finset.mem_filter.mp hn'
      have hn'_lt : n' < z'.length := Finset.mem_range.mp hn'f.1
      have hn'_xi : R_per + 1 + ξ₀ ≤ n' := hn'f.2.1
      have hn_b := hDE_b n hnD
      let t := n + n' - (R_per + 1)
      have ht_b : R_per + 1 - ξ₀ ≤ t ∧ t ≤ R_per ∧ n + ξ₀ ≤ t :=
        ⟨by have := ht_lower n hnD n' hn'_lt hn'_xi hsum hpal; omega, by omega, by omega⟩
      have hrev1 : listSlice z' (t - ξ₀ + 1) (t + 1) =
          (listSlice z' (R_per + 1) (R_per + ξ₀ + 1)).reverse := by
        have h1 : listSlice z' (R_per + 1) (R_per + ξ₀ + 1) =
            (listSlice z' (t - ξ₀ + 1) (t + 1)).reverse := by
          have ha : n + n' - t = R_per + 1 := by omega
          have hb : n + n' - (t - ξ₀ + 1) + 1 = R_per + ξ₀ + 1 := by omega
          rw [← ha, ← hb]
          exact listSlice_reverse_of_pal hpal (by omega) (by omega) (by omega) hn'_lt
        rw [h1, List.reverse_reverse]
      have hrev2 : listSlice z' (t_max - ξ₀ + 1) (t_max + 1) =
          (listSlice z' (R_per + 1) (R_per + ξ₀ + 1)).reverse := by
        have h1 : listSlice z' (R_per + 1) (R_per + ξ₀ + 1) =
            (listSlice z' (t_max - ξ₀ + 1) (t_max + 1)).reverse := by
          have ha : n_max + n'_max - t_max = R_per + 1 := by omega
          have hb : n_max + n'_max - (t_max - ξ₀ + 1) + 1 = R_per + ξ₀ + 1 := by omega
          rw [← ha, ← hb]
          exact listSlice_reverse_of_pal hmax_pal (by omega) (by omega) (by omega) hn'_max_lt
        rw [h1, List.reverse_reverse]
      have heq_t : listSlice z' (t - ξ₀ + 1) (t + 1) = listSlice z' (t_max - ξ₀ + 1) (t_max + 1) :=
        hrev1.trans hrev2.symm
      let W := listSlice z' L_per (R_per + 1)
      have hW_slice1 : listSlice z' (t - ξ₀ + 1) (t + 1) =
          listSlice W (t - ξ₀ + 1 - L_per) (t - ξ₀ + 1 - L_per + ξ₀) := by
        simp only [W]
        rw [listSlice_listSlice _ (by omega) (by omega)]
        congr 1 <;> omega
      have hW_slice2 : listSlice z' (t_max - ξ₀ + 1) (t_max + 1) =
          listSlice W (t_max - ξ₀ + 1 - L_per) (t_max - ξ₀ + 1 - L_per + ξ₀) := by
        simp only [W]
        rw [listSlice_listSlice _ (by omega) (by omega)]
        congr 1 <;> omega
      have heq_W : listSlice W (t - ξ₀ + 1 - L_per) (t - ξ₀ + 1 - L_per + ξ₀) =
          listSlice W (t_max - ξ₀ + 1 - L_per) (t_max - ξ₀ + 1 - L_per + ξ₀) := by
        rw [← hW_slice1, ← hW_slice2, heq_t]
      have hW_len : W.length = R_per + 1 - L_per := listSlice_length _ (by omega) (by omega)
      by_cases hle : t ≤ t_max
      · have h1 := eq_of_equal_factors_minPer hW (t - ξ₀ + 1 - L_per) (t_max - ξ₀ + 1 - L_per)
          (by omega) (by rw [← hmin]; omega) (by rw [← hmin, hW_len]; omega)
          (by simpa only [← hmin] using heq_W)
        omega
      · have h1 := eq_of_equal_factors_minPer hW (t_max - ξ₀ + 1 - L_per) (t - ξ₀ + 1 - L_per)
          (by omega) (by rw [← hmin]; omega) (by rw [← hmin, hW_len]; omega)
          (by simpa only [← hmin] using heq_W.symm)
        omega
    let S_src := (Finset.Icc n_max (n_max + ξ₀ - 1)).filter (fun x => ∃ y ∈ E, x % ξ₀ = y % ξ₀)
    have hS_src_sub : ∀ x ∈ S_src, n_max ≤ x ∧ x ≤ n_max + ξ₀ - 1 := fun x hx =>
      Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hS_src_mod : ∀ x ∈ S_src, ∃ y ∈ E, x % ξ₀ = y % ξ₀ := fun x hx =>
      (Finset.mem_filter.mp hx).2
    have ih_loc : ∀ A₁ B₁ A₂ B₂ (G : Finset ℕ),
        A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
        IsNPSIn z' A₁ B₁ m G → (∀ x ∈ G, A₂ ≤ x ∧ x ≤ B₂) →
        ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
          (∀ G' ∈ F, IsNPSIn z' A₂ B₂ m G') ∧ G ⊆ F.biUnion id :=
      fun A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6
    rcases shift_cover_window ih_loc hξ₀_pos hLu huv hvR (by omega) hv_xi hper₀ hE
      hn_max_b.1 (by omega) (by omega) (by omega) hS_src_sub hS_src_mod with
      ⟨F_src, hF_card, hF_nps, hF_sub⟩
    let u' := n_max + n'_max - (n_max + ξ₀ - 1)
    let v' := n_max + n'_max - n_max
    have hu'_b : R_per + 1 ≤ u' ∧ u' ≤ v' ∧ v' ≤ n'_max ∧ v' < u' + ξ₀ :=
      ⟨by omega, by omega, by omega, by omega⟩
    have hrev_src : listSlice z' u' (v' + 1) = (listSlice z' n_max (n_max + ξ₀ - 1 + 1)).reverse := by
      have h1 : n_max + n'_max - n_max + 1 = v' + 1 := rfl
      rw [← h1]
      exact listSlice_reverse_of_pal hmax_pal le_rfl (by omega) (by omega) hn'_max_lt
    let wrap : Finset ℕ → Finset ℕ := fun G =>
      let G' := G.image (fun x => n_max + n'_max - x)
      S₃.filter (fun n' => ∃ y ∈ G', n' % ξ₀ = y % ξ₀)
    refine ⟨F_src.image wrap, Finset.card_image_le.trans hF_card, ?_, ?_⟩
    · intro E_out hE_out
      rcases Finset.mem_image.mp hE_out with ⟨G, hGF, rfl⟩
      let G' := G.image (fun x => n_max + n'_max - x)
      have hG'_nps : IsNPSIn z' u' v' m G' := by
        have hr := isNPSIn_reverse m n_max (n_max + ξ₀ - 1) u' v' G (by omega) (by omega)
          hu'_b.2.1 (by omega : v' < z'.length) (by omega) hrev_src (hF_nps G hGF)
        have hEq : G.image (fun x => u' + (n_max + ξ₀ - 1) - x) = G' := by
          ext z
          simp only [G', Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxb : n_max ≤ x ∧ x ≤ n_max + ξ₀ - 1 := by
              cases m with
              | zero => exact (hF_nps G hGF).1 x hx
              | succ m => exact (hF_nps G hGF).1 x hx
            exact ⟨x, hx, by omega⟩
          · rintro ⟨x, hx, rfl⟩
            have hxb : n_max ≤ x ∧ x ≤ n_max + ξ₀ - 1 := by
              cases m with
              | zero => exact (hF_nps G hGF).1 x hx
              | succ m => exact (hF_nps G hGF).1 x hx
            exact ⟨x, hx, by omega⟩
        rwa [hEq] at hr
      have hwrap_nps1 : IsNPSIn z' 0 (z'.length - 1) (m + 1) (wrap G) := by
        refine ⟨fun x hx => ⟨Nat.zero_le x, by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          omega⟩, fun _hne => ?_⟩
        refine ⟨ξ₀, R_per + 1, n'_max, u', v', G', hξ₀_pos, Nat.zero_le _, by omega, by omega,
          hu'_b.1, hu'_b.2.1, hu'_b.2.2.1, hu'_b.2.2.2, hper_right, ?_, hG'_nps, ?_⟩
        · intro x hx
          have hxf := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
          exact ⟨by have := hxf.2.1; omega, Finset.le_max' S₃ x (Finset.mem_filter.mp hx).1⟩
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
      exact ⟨fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
        isNPSIn_succ (by omega) hwrap_nps1⟩
    · intro n' hn'
      have hn'f := Finset.mem_filter.mp hn'
      rcases hn'f.2.2 with ⟨n, hnD, hsum, hpal⟩
      have ht_eq := ht_eq_all n' hn' n hnD hsum hpal
      rcases hDE_mod n hnD with ⟨y, hyE, hny_mod⟩
      rcases exists_mod_witness_in_range (n := n) (a := n_max) hξ₀_pos with ⟨r, hr, hmod_r⟩
      let x := n_max + r
      have hx_mem : x ∈ S_src :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, y, hyE, hmod_r.trans hny_mod⟩
      rcases Finset.mem_biUnion.mp (hF_sub hx_mem) with ⟨G, hGF, hxG⟩
      refine Finset.mem_biUnion.mpr ⟨wrap G, Finset.mem_image_of_mem wrap hGF,
        Finset.mem_filter.mpr ⟨hn', n_max + n'_max - x, Finset.mem_image_of_mem _ hxG, ?_⟩⟩
      have hn_b := hDE_b n hnD
      have hsum_eq : n + n' = n_max + n'_max := by omega
      have hstep : n' + x ≡ (n_max + n'_max - x) + x [MOD ξ₀] := by
        have hx_le : x ≤ n_max + n'_max := by omega
        calc n' + x ≡ n' + n [MOD ξ₀] := Nat.ModEq.add_left n' hmod_r
          _ = n + n' := by ring
          _ = n_max + n'_max := hsum_eq
          _ = (n_max + n'_max - x) + x := by omega
      exact (Nat.ModEq.add_right_cancel' x hstep)
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp
lemma far_pal_gt_R_plus_xi {β : Type} {z' : List β} {L_per R_per ξ₀ n n' : ℕ}
    (hLR : L_per ≤ R_per) (hR_lt : R_per + 1 < z'.length)
    (hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀)
    (hnot : ¬ HasPeriod (listSlice z' L_per (R_per + 2)) ξ₀)
    (hn_b : L_per ≤ n ∧ n + 2 * ξ₀ ≤ R_per)
    (hn'z : n' < z'.length) (hRn' : R_per < n')
    (hpal : IsPal (listSlice z' n (n' + 1))) :
    R_per + 1 + ξ₀ ≤ n' := by
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  have hbreak := max_prolongation_break hLR hR_lt hper₀ (dvd_refl ξ₀) hξ₀_pos hnot
  by_contra hlt
  have hn'_lt : n' < R_per + 1 + ξ₀ := Nat.lt_of_not_le hlt
  let t := n + n' - (R_per + 1)
  have ht_b : L_per ≤ t ∧ t + ξ₀ ≤ R_per := ⟨by omega, by omega⟩
  have hlen_pal : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
    listSlice_length _ (by omega) (by omega)
  have hrefl : ∀ x (hx1 : n ≤ x) (hx2 : x ≤ n'),
      z'[x]'(by omega) = z'[n + n' - x]'(by omega) := by
    intro x hx1 hx2
    have hidx : x - n < (listSlice z' n (n' + 1)).length := by rw [hlen_pal]; omega
    have hp := pal_getElem hpal hidx
    rw [listSlice_getElem _ hidx (by omega),
      listSlice_getElem _ (by rw [hlen_pal]; omega) (by omega)] at hp
    exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
      (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen_pal]; omega)))
  have h_R1 : z'[R_per + 1]'hR_lt = z'[t]'(by omega) := by
    have h1 := hrefl (R_per + 1) (by omega) (by omega)
    exact h1.trans (list_getElem_congr (by omega) (by omega) (by omega))
  have h_R2 : z'[R_per + 1 - ξ₀]'(by omega) = z'[t + ξ₀]'(by omega) := by
    have h1 := hrefl (R_per + 1 - ξ₀) (by omega) (by omega)
    exact h1.trans (list_getElem_congr (by omega) (by omega) (by omega))
  have h_per_t : z'[t]'(by omega) = z'[t + ξ₀]'(by omega) := by
    have hlenW : (listSlice z' L_per (R_per + 1)).length = R_per + 1 - L_per :=
      listSlice_length _ (by omega) (by omega)
    have hp := hper₀.2 (t - L_per) (by rw [hlenW]; omega)
    rw [listSlice_getElem _ (by rw [hlenW]; omega) (by omega),
      listSlice_getElem _ (by rw [hlenW]; omega) (by omega)] at hp
    exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
      (hp.trans (list_getElem_congr (by omega) (by omega) (by omega)))
  exact hbreak.2.2 (h_R2.trans (h_per_t.symm.trans h_R1.symm))

lemma nps_palStep_case3B2_one {α : Type} {z' : List (Option α)} {m L_per R_per ξ₀ u v B_m L' : ℕ}
    {E D_E : Finset ℕ}
    (hLR : L_per ≤ R_per) (hR_lt : R_per + 1 < z'.length)
    (hW : listSlice z' L_per (R_per + 1) ≠ [])
    (hmin : ξ₀ = Nat.find (exists_period_self hW))
    (h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hnot : ¬ HasPeriod (listSlice z' L_per (R_per + 2)) ξ₀)
    (hLu : L_per ≤ u) (huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_nps : IsNPSIn z' 0 (z'.length - 1) (m + 1) D_E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀)
    (ih : ∀ C, IsNPS z' m C → ∃ F : Finset (Finset ℕ), F.card ≤ B_m ∧
      (∀ G ∈ F, IsNPS z' (m + 1) G) ∧ PalStep z' C ⊆ F.biUnion id)
    (hL' : L' ∈ lowOrderLengths (listSlice z' (R_per + 1) z'.length)) :
    let U := listSlice z' (R_per + 1) z'.length
    let hne_UL : U.take L' ≠ [] := by
      have hU_len : U.length = z'.length - (R_per + 1) := listSlice_length _ (by omega) le_rfl
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL').1).2
      rw [← List.length_pos_iff_ne_nil, List.length_take, hU_len]
      omega
    let d := Nat.find (exists_period_self hne_UL)
    let D_far := D_E.filter (fun n => n + 2 * ξ₀ ≤ R_per)
    let S_L := (Finset.range z'.length).filter (fun n' =>
      R_per < n' ∧ ∃ n ∈ D_far, 2 * R_per + 2 ≤ n + n' ∧
        z'[n]? = some none ∧ z'[n']? = some none ∧ IsPal (listSlice z' n (n' + 1)) ∧
        let s := n + n' - (R_per + 1)
        R_per + L' ≤ s ∧ HasPeriod (listSlice z' (R_per + 1) (s + 1)) d ∧ (s - R_per) % d = L' % d)
    ∃ F : Finset (Finset ℕ), F.card ≤ 3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ S_L ⊆ F.biUnion id := by
  intro U hne_UL d D_far S_L
  have hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀ := by
    rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  have hmin₀ : ∀ d' < ξ₀, ¬ HasPeriod (listSlice z' L_per (R_per + 1)) d' := by
    rw [hmin]; exact fun d' hd' => Nat.find_min (exists_period_self hW) hd'
  have hξ₀_pos : 0 < ξ₀ := hper₀.1
  have hd_pos : 0 < d := (Nat.find_spec (exists_period_self hne_UL)).1
  have hbreak := max_prolongation_break hLR hR_lt hper₀ (dvd_refl ξ₀) hξ₀_pos hnot
  let Valid := fun n n' =>
    n ∈ D_far ∧ n' ∈ S_L ∧ 2 * R_per + 2 ≤ n + n' ∧
      z'[n]? = some none ∧ z'[n']? = some none ∧ IsPal (listSlice z' n (n' + 1)) ∧
      let s := n + n' - (R_per + 1)
      R_per + L' ≤ s ∧ HasPeriod (listSlice z' (R_per + 1) (s + 1)) d ∧ (s - R_per) % d = L' % d
  let S_s := (Finset.Ico (R_per + 1) z'.length).filter (fun s =>
    ∃ n n', Valid n n' ∧ s = n + n' - (R_per + 1))
  have hs_props : ∀ s ∈ S_s, ∀ n n', Valid n n' → s = n + n' - (R_per + 1) →
      R_per + 1 ≤ s ∧ s + 2 * ξ₀ < n' ∧ n' < z'.length ∧
      z'[s]? ≠ z'[s + ξ₀]? ∧
      listSlice z' (s + 1) (s + 2 * ξ₀ + 1) =
        (listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1)).reverse := by
    intro s _ n n' hV hs_eq
    rcases hV with ⟨hnD, hn'S, hsum, _, _, hpal, _⟩
    have hn_far := (Finset.mem_filter.mp hnD).2
    have hn_b := hDE_b n (Finset.mem_filter.mp hnD).1
    have hn'_lt : n' < z'.length := Finset.mem_range.mp (Finset.mem_filter.mp hn'S).1
    have hs_b : R_per + 1 ≤ s ∧ s + 2 * ξ₀ < n' := ⟨by omega, by omega⟩
    have hlen_pal : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
      listSlice_length _ (by omega) (by omega)
    have hrefl : ∀ x (hx1 : n ≤ x) (hx2 : x ≤ n'),
        z'[x]'(by omega) = z'[n + n' - x]'(by omega) := by
      intro x hx1 hx2
      have hidx : x - n < (listSlice z' n (n' + 1)).length := by rw [hlen_pal]; omega
      have hp := pal_getElem hpal hidx
      rw [listSlice_getElem _ hidx (by omega),
        listSlice_getElem _ (by rw [hlen_pal]; omega) (by omega)] at hp
      exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
        (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen_pal]; omega)))
    have hneq : z'[s]? ≠ z'[s + ξ₀]? := by
      have h1 : z'[s]'(by omega) = z'[R_per + 1]'hR_lt := by
        have hp := hrefl s (by omega) (by omega)
        exact hp.trans (list_getElem_congr (by omega) (by omega) (by omega))
      have h2 : z'[s + ξ₀]'(by omega) = z'[R_per + 1 - ξ₀]'(by omega) := by
        have hp := hrefl (s + ξ₀) (by omega) (by omega)
        exact hp.trans (list_getElem_congr (by omega) (by omega) (by omega))
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h1, h2]
      intro hopt
      exact hbreak.2.2 (Option.some.inj hopt).symm
    have hrev_2xi : listSlice z' (s + 1) (s + 2 * ξ₀ + 1) =
        (listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1)).reverse := by
      have ha : n + n' - R_per = s + 1 := by omega
      have hb : n + n' - (R_per + 1 - 2 * ξ₀) + 1 = s + 2 * ξ₀ + 1 := by omega
      rw [← ha, ← hb]
      exact listSlice_reverse_of_pal hpal (by omega) (by omega) (by omega) hn'_lt
    exact ⟨hs_b.1, hs_b.2, hn'_lt, hneq, hrev_2xi⟩
  have hs_gap : ∀ s₁ ∈ S_s, ∀ s₂ ∈ S_s, s₁ < s₂ → s₁ + ξ₀ ≤ s₂ := by
    intro s₁ hs1 s₂ hs2 hs12
    rcases (Finset.mem_filter.mp hs1).2 with ⟨n₁, n'₁, hV1, heq1⟩
    rcases (Finset.mem_filter.mp hs2).2 with ⟨n₂, n'₂, hV2, heq2⟩
    have hp1 := hs_props s₁ hs1 n₁ n'₁ hV1 heq1
    have hp2 := hs_props s₂ hs2 n₂ n'₂ hV2 heq2
    by_contra hlt
    let Δ := s₂ - s₁
    have hΔ_b : 0 < Δ ∧ Δ < ξ₀ := ⟨by omega, by omega⟩
    let V₂ := (listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1)).reverse
    have hV2_len : V₂.length = 2 * ξ₀ := by
      rw [List.length_reverse, listSlice_length _ (by omega) (by omega)]
      omega
    have hper_V2_xi : HasPeriod V₂ ξ₀ := by
      refine hasPeriod_reverse ?_
      have hsub : listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1) =
          listSlice (listSlice z' L_per (R_per + 1)) (R_per + 1 - 2 * ξ₀ - L_per) (R_per + 1 - L_per) := by
        rw [listSlice_listSlice _ (by omega) (by omega)]
        congr 1 <;> omega
      rw [hsub]
      exact hasPeriod_listSlice hper₀
    have hper_V2_Δ : HasPeriod V₂ Δ := by
      refine ⟨hΔ_b.1, fun i hi => ?_⟩
      rw [hV2_len] at hi
      have hlen1 : (listSlice z' (s₁ + 1) (s₁ + 2 * ξ₀ + 1)).length = 2 * ξ₀ := by
        rw [listSlice_length z' (by omega) (by have := hp1.2.1; have := hp1.2.2.1; omega)]; omega
      have hlen2 : (listSlice z' (s₂ + 1) (s₂ + 2 * ξ₀ + 1)).length = 2 * ξ₀ := by
        rw [listSlice_length z' (by omega) (by have := hp2.2.1; have := hp2.2.2.1; omega)]; omega
      have hget_V2 : ∀ k (hk : k < 2 * ξ₀),
          V₂[k]'(by rw [hV2_len]; exact hk) = z'[s₁ + 1 + k]'(by have := hp1.2.1; have := hp1.2.2.1; omega) ∧
          V₂[k]'(by rw [hV2_len]; exact hk) = z'[s₂ + 1 + k]'(by have := hp2.2.1; have := hp2.2.2.1; omega) := by
        intro k hk
        have h1 : V₂[k]'(by rw [hV2_len]; exact hk) =
            (listSlice z' (s₁ + 1) (s₁ + 2 * ξ₀ + 1))[k]'(by rw [hlen1]; exact hk) := by
          have hc := congr_arg (fun l : List (Option α) => l[k]?) hp1.2.2.2.2
          rw [List.getElem?_eq_getElem (by rw [hlen1]; exact hk),
            List.getElem?_eq_getElem (by rw [hV2_len]; exact hk)] at hc
          exact (Option.some.inj hc).symm
        have h2 : V₂[k]'(by rw [hV2_len]; exact hk) =
            (listSlice z' (s₂ + 1) (s₂ + 2 * ξ₀ + 1))[k]'(by rw [hlen2]; exact hk) := by
          have hc := congr_arg (fun l : List (Option α) => l[k]?) hp2.2.2.2.2
          rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hk),
            List.getElem?_eq_getElem (by rw [hV2_len]; exact hk)] at hc
          exact (Option.some.inj hc).symm
        rw [listSlice_getElem _ (by rw [hlen1]; exact hk) (by have := hp1.2.1; have := hp1.2.2.1; omega)] at h1
        rw [listSlice_getElem _ (by rw [hlen2]; exact hk) (by have := hp2.2.1; have := hp2.2.2.1; omega)] at h2
        exact ⟨h1, h2⟩
      have ha := (hget_V2 i (by omega)).2
      have hb := (hget_V2 (i + Δ) (by omega)).1
      have hc : z'[s₂ + 1 + i]'(by have := hp2.2.1; have := hp2.2.2.1; omega) =
          z'[s₁ + 1 + (i + Δ)]'(by have := hp1.2.1; have := hp1.2.2.1; omega) :=
        list_getElem_congr (by omega) (by omega) (by omega)
      exact ha.trans (hc.trans hb.symm)
    have hfw := fine_wilf hper_V2_Δ hper_V2_xi (by
      rw [hV2_len]; have := Nat.gcd_pos_of_pos_right Δ hξ₀_pos; omega)
    set g := Nat.gcd Δ ξ₀
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Δ hξ₀_pos
    have hg_lt : g < ξ₀ := lt_of_le_of_lt (Nat.gcd_le_left ξ₀ hΔ_b.1) hΔ_b.2
    have hg_dvd : g ∣ ξ₀ := Nat.gcd_dvd_right Δ ξ₀
    have hper_sub : HasPeriod (listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1)) g := by
      have hrev_eq : listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1) = V₂.reverse := by
        simp [V₂]
      rw [hrev_eq]
      exact hasPeriod_reverse hfw
    have hW_sub : listSlice z' (R_per + 1 - 2 * ξ₀) (R_per + 1) =
        listSlice (listSlice z' L_per (R_per + 1)) (R_per + 1 - 2 * ξ₀ - L_per) (R_per + 1 - L_per) := by
      rw [listSlice_listSlice _ (by omega) (by omega)]
      congr 1 <;> omega
    have hW_len : R_per + 1 - L_per ≤ (listSlice z' L_per (R_per + 1)).length := by
      rw [listSlice_length _ (by omega) (by omega)]
    have hW_g := hasPeriod_of_subslice_dvd (a := R_per + 1 - 2 * ξ₀ - L_per) (b := R_per + 1 - L_per)
      hper₀ hg_pos hg_dvd (by omega) hW_len (by rw [← hW_sub]; exact hper_sub)
    exact hmin₀ g hg_lt hW_g
  have reflect_fixed_s : ∀ s ∈ S_s,
      let S_fixed := S_L.filter (fun n' => ∃ n, Valid n n' ∧ s = n + n' - (R_per + 1))
      ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) ∧
        (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ S_fixed ⊆ F.biUnion id := by
    intro s hs S_fixed
    by_cases hSne : S_fixed.Nonempty
    · let n'_max := S_fixed.max' hSne
      have hn'_max_mem := Finset.max'_mem S_fixed hSne
      rcases (Finset.mem_filter.mp hn'_max_mem).2 with ⟨n_min, hV_min, hs_eq_min⟩
      have hV_min_copy := hV_min
      rcases hV_min with ⟨hn_min_far, _, hsum_min, _, _, hpal_min, _, hper_d_min, _⟩
      have hn_min_b := hDE_b n_min (Finset.mem_filter.mp hn_min_far).1
      have hn'_max_lt : n'_max < z'.length :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn'_max_mem).1).1
      let D_sub := D_E.filter (fun n => ∃ n' ∈ S_fixed, Valid n n' ∧ s = n + n' - (R_per + 1))
      have hD_sub_ne : D_sub.Nonempty := ⟨n_min, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn_min_far).1, n'_max, hn'_max_mem, hV_min_copy, hs_eq_min⟩⟩
      have hD_sub_b : ∀ n ∈ D_sub, n_min ≤ n ∧ n ≤ R_per := by
        intro n hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨n', hn'S, _, hs_eq⟩
        have hn'_le : n' ≤ n'_max := Finset.le_max' S_fixed n' hn'S
        have hn_b := hDE_b n (Finset.mem_filter.mp hn).1
        omega
      have hD_sub_nps : IsNPSIn z' 0 (z'.length - 1) (m + 1) D_sub :=
        isNPSIn_subset (Finset.filter_subset _ _) hDE_nps
      rcases isNPSIn_localize (m + 1) 0 (z'.length - 1) n_min R_per D_sub
          (Nat.zero_le n_min) (by omega) (by omega) (by omega) hD_sub_nps hD_sub_b with
        ⟨F_loc, hF_loc_card, hF_loc_nps, hF_loc_sub⟩
      let u' := n_min + n'_max - R_per
      let v' := n'_max
      have hu'_b : R_per + 1 ≤ u' ∧ u' ≤ v' ∧ v' < z'.length := ⟨by omega, by omega, hn'_max_lt⟩
      have hrev_R : listSlice z' u' (v' + 1) = (listSlice z' n_min (R_per + 1)).reverse := by
        have h1 : n_min + n'_max - n_min + 1 = v' + 1 := by omega
        rw [← h1]
        exact listSlice_reverse_of_pal hpal_min le_rfl (by omega) (by omega) hn'_max_lt
      let mkOut : Finset ℕ → Finset ℕ := fun C => C.image (fun n => n_min + n'_max - n)
      refine ⟨F_loc.image mkOut, Finset.card_image_le.trans hF_loc_card, ?_, ?_⟩
      · intro E' hE'
        rcases Finset.mem_image.mp hE' with ⟨C, hCF, rfl⟩
        have hC_rev := isNPSIn_reverse (m + 1) n_min R_per u' v' C (by omega) (by omega)
          hu'_b.2.1 hn'_max_lt (by omega) hrev_R (hF_loc_nps C hCF)
        have hEq : C.image (fun x => u' + R_per - x) = mkOut C := by
          ext z
          simp only [mkOut, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxb := (hF_loc_nps C hCF).1 x hx
            exact ⟨x, hx, by omega⟩
          · rintro ⟨x, hx, rfl⟩
            have hxb := (hF_loc_nps C hCF).1 x hx
            exact ⟨x, hx, by omega⟩
        rw [hEq] at hC_rev
        have hwid := isNPSIn_widen (Nat.zero_le u') (by omega : v' ≤ z'.length - 1) hC_rev
        refine ⟨fun x hx => Finset.mem_range.mpr (by have := hwid.1 x hx; omega),
          isNPSIn_succ (by omega) hwid⟩
      · intro n' hn'
        rcases (Finset.mem_filter.mp hn').2 with ⟨n, hVn, hs_eq⟩
        have hn_far := hVn.1
        have hn_sub : n ∈ D_sub := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hn_far).1, n', hn', hVn, hs_eq⟩
        rcases Finset.mem_biUnion.mp (hF_loc_sub hn_sub) with ⟨C, hCF, hnC⟩
        refine Finset.mem_biUnion.mpr ⟨mkOut C, Finset.mem_image_of_mem mkOut hCF,
          Finset.mem_image.mpr ⟨n, hnC, ?_⟩⟩
        omega
    · refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp
  by_cases hSs_ne : S_s.Nonempty
  · let s_max := S_s.max' hSs_ne
    have hs_max_mem := Finset.max'_mem S_s hSs_ne
    rcases (Finset.mem_filter.mp hs_max_mem).2 with ⟨n_smax, n'_smax, hV_smax, heq_smax⟩
    have hper_smax : HasPeriod (listSlice z' (R_per + 1) (s_max + 1)) d := by
      have h1 := hV_smax.2.2.2.2.2.2.2.1
      rwa [← heq_smax] at h1
    have hmod_smax : (s_max - R_per) % d = L' % d := by
      have h1 := hV_smax.2.2.2.2.2.2.2.2
      rwa [← heq_smax] at h1
    have hs_max_lt : s_max < z'.length := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs_max_mem).1).2
    have hs_max_ge : R_per + 1 ≤ s_max := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs_max_mem).1).1
    rcases reflect_fixed_s s_max hs_max_mem with ⟨F_max, hF_max_card, hF_max_nps, hF_max_sub⟩
    let S_s_rest := S_s.erase s_max
    have hmid_cover : ∃ F_mid : Finset (Finset ℕ), F_mid.card ≤ 3 ^ (m + 1) ∧
        (∀ E' ∈ F_mid, IsNPS z' (m + 2) E') ∧
        (∀ n' ∈ S_L, ∀ hrest_ne : S_s_rest.Nonempty,
          (∃ n, Valid n n' ∧ S_s_rest.max' hrest_ne = n + n' - (R_per + 1)) → n' ∈ F_mid.biUnion id) := by
      by_cases hrest_ne : S_s_rest.Nonempty
      · let s_mid := S_s_rest.max' hrest_ne
        have hs_mid_mem : s_mid ∈ S_s := Finset.mem_of_mem_erase (Finset.max'_mem S_s_rest hrest_ne)
        rcases reflect_fixed_s s_mid hs_mid_mem with ⟨F_mid, hF_mid_card, hF_mid_nps, hF_mid_sub⟩
        refine ⟨F_mid, hF_mid_card, hF_mid_nps, fun n' hn' hne' hnex => ?_⟩
        exact hF_mid_sub (Finset.mem_filter.mpr ⟨hn', hnex⟩)
      · exact ⟨∅, by simp, by simp, fun _ _ hne _ => absurd hne hrest_ne⟩
    rcases hmid_cover with ⟨F_mid, hF_mid_card, hF_mid_nps, hF_mid_sub⟩
    let S_tail_n' := S_L.filter (fun n' => n' ∉ F_max.biUnion id ∧ n' ∉ F_mid.biUnion id)
    have htail_bound : ∀ n' ∈ S_tail_n', ∀ n, Valid n n' →
        let s := n + n' - (R_per + 1)
        s + d + ξ₀ ≤ s_max ∧ n' < s + d + ξ₀ := by
      intro n' hn' n hV s
      have hn'S := (Finset.mem_filter.mp hn').1
      have hnot_max := (Finset.mem_filter.mp hn').2.1
      have hnot_mid := (Finset.mem_filter.mp hn').2.2
      have hs_mem : s ∈ S_s := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by have := hV.2.2.1; omega, by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hn'S).1
          have := hDE_b n (Finset.mem_filter.mp hV.1).1
          omega⟩, n, n', hV, rfl⟩
      have hs_ne_max : s ≠ s_max := by
        intro heq
        apply hnot_max
        exact hF_max_sub (Finset.mem_filter.mpr ⟨hn'S, n, hV, heq.symm⟩)
      have hs_in_rest : s ∈ S_s_rest := Finset.mem_erase.mpr ⟨hs_ne_max, hs_mem⟩
      have hrest_ne : S_s_rest.Nonempty := ⟨s, hs_in_rest⟩
      let s_mid := S_s_rest.max' hrest_ne
      have hs_mid_mem : s_mid ∈ S_s := Finset.mem_of_mem_erase (Finset.max'_mem S_s_rest hrest_ne)
      have hs_ne_mid : s ≠ s_mid := by
        intro heq
        apply hnot_mid
        exact hF_mid_sub n' hn'S hrest_ne ⟨n, hV, heq.symm⟩
      have hs_lt_mid : s < s_mid :=
        lt_of_le_of_ne (Finset.le_max' S_s_rest s hs_in_rest) hs_ne_mid
      have hs_mid_lt_max : s_mid < s_max := by
        have hmem_m := Finset.max'_mem S_s_rest hrest_ne
        have hne := (Finset.mem_erase.mp hmem_m).1
        exact lt_of_le_of_ne (Finset.le_max' S_s s_mid hs_mid_mem) hne
      have hgap := hs_gap s hs_mem s_mid hs_mid_mem hs_lt_mid
      rcases (Finset.mem_filter.mp hs_mid_mem).2 with ⟨n_m, n'_m, hV_m, heq_m⟩
      have hmod_mid : (s_mid - R_per) % d = L' % d := by
        have h1 := hV_m.2.2.2.2.2.2.2.2
        rwa [← heq_m] at h1
      have hd_dvd_mid : d ∣ (s_max - s_mid) := by
        have hs_mid_ge : R_per + 1 ≤ s_mid := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs_mid_mem).1).1
        have hmod_eq : (s_max - R_per) % d = (s_mid - R_per) % d := hmod_smax.trans hmod_mid.symm
        have hsub_add : s_max - R_per = (s_mid - R_per) + (s_max - s_mid) := by omega
        have hmod_z : ((s_mid - R_per) + (s_max - s_mid)) % d = (s_mid - R_per + 0) % d := by
          rw [← hsub_add, hmod_eq, Nat.add_zero]
        have hd0 : (s_max - s_mid) % d = 0 := by
          simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' (s_mid - R_per) hmod_z
        exact Nat.dvd_of_mod_eq_zero hd0
      have hs_mid_d : s_mid + d ≤ s_max := by
        have := Nat.le_of_dvd (by omega) hd_dvd_mid
        omega
      refine ⟨by omega, ?_⟩
      by_contra hn'_ge
      have hn'_ge' : s + d + ξ₀ ≤ n' := Nat.le_of_not_lt hn'_ge
      have hprops := hs_props s hs_mem n n' hV rfl
      have hpal := hV.2.2.2.2.2.1
      have hn_b := hDE_b n (Finset.mem_filter.mp hV.1).1
      have hn'_lt := hprops.2.2.1
      have hlen_pal : (listSlice z' n (n' + 1)).length = n' + 1 - n :=
        listSlice_length _ (by omega) (by omega)
      have hrefl : ∀ x (hx1 : n ≤ x) (hx2 : x ≤ n'),
          z'[x]'(by omega) = z'[n + n' - x]'(by omega) := by
        intro x hx1 hx2
        have hidx : x - n < (listSlice z' n (n' + 1)).length := by rw [hlen_pal]; omega
        have hp := pal_getElem hpal hidx
        rw [listSlice_getElem _ hidx (by omega),
          listSlice_getElem _ (by rw [hlen_pal]; omega) (by omega)] at hp
        exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
          (hp.trans (list_getElem_congr (by omega) (by omega) (by rw [hlen_pal]; omega)))
      have hsum_rel : n + d + ξ₀ ≤ R_per + 1 := by omega
      have h1 : z'[s]'(by omega) = z'[s + d]'(by omega) := by
        have hlen_s : (listSlice z' (R_per + 1) (s_max + 1)).length = s_max + 1 - (R_per + 1) :=
          listSlice_length _ (by omega) (by omega)
        have hp := hper_smax.2 (s - (R_per + 1)) (by rw [hlen_s]; omega)
        rw [listSlice_getElem _ (by rw [hlen_s]; omega) (by omega),
          listSlice_getElem _ (by rw [hlen_s]; omega) (by omega)] at hp
        exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
          (hp.trans (list_getElem_congr (by omega) (by omega) (by omega)))
      have h2 : z'[s + ξ₀]'(by omega) = z'[s + d + ξ₀]'(by omega) := by
        have hlen_s : (listSlice z' (R_per + 1) (s_max + 1)).length = s_max + 1 - (R_per + 1) :=
          listSlice_length _ (by omega) (by omega)
        have hp := hper_smax.2 (s + ξ₀ - (R_per + 1)) (by rw [hlen_s]; omega)
        rw [listSlice_getElem _ (by rw [hlen_s]; omega) (by omega),
          listSlice_getElem _ (by rw [hlen_s]; omega) (by omega)] at hp
        exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
          (hp.trans (list_getElem_congr (by omega) (by omega) (by omega)))
      have h3 : z'[s + d]'(by omega) = z'[R_per + 1 - d]'(by omega) := by
        have hp := hrefl (s + d) (by omega) (by omega)
        exact hp.trans (list_getElem_congr (by omega) (by omega) (by omega))
      have h4 : z'[s + d + ξ₀]'(by omega) = z'[R_per + 1 - d - ξ₀]'(by omega) := by
        have hp := hrefl (s + d + ξ₀) (by omega) (by omega)
        exact hp.trans (list_getElem_congr (by omega) (by omega) (by omega))
      have h5 : z'[R_per + 1 - d - ξ₀]'(by omega) = z'[R_per + 1 - d]'(by omega) := by
        have hlenW : (listSlice z' L_per (R_per + 1)).length = R_per + 1 - L_per :=
          listSlice_length _ (by omega) (by omega)
        have hp := hper₀.2 (R_per + 1 - d - ξ₀ - L_per) (by rw [hlenW]; omega)
        rw [listSlice_getElem _ (by rw [hlenW]; omega) (by omega),
          listSlice_getElem _ (by rw [hlenW]; omega) (by omega)] at hp
        exact (list_getElem_congr (by omega) (by omega) (by omega)).trans
          (hp.trans (list_getElem_congr (by omega) (by omega) (by omega)))
      have hneq_opt := hprops.2.2.2.1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hneq_opt
      exact hneq_opt (congrArg some (h1.trans (h3.trans (h5.symm.trans (h4.symm.trans h2.symm)))))
    let S_a := S_tail_n'.filter (fun n' => ∃ n, Valid n n' ∧ R_per + 1 < n + d)
    have hSa_cover : ∃ F_a : Finset (Finset ℕ), F_a.card ≤ 3 ^ (m + 1) ∧
        (∀ E' ∈ F_a, IsNPS z' (m + 2) E') ∧ S_a ⊆ F_a.biUnion id := by
      by_cases hSane : S_a.Nonempty
      · let D_a := D_far.filter (fun n => R_per + 1 < n + d ∧ ∃ n' ∈ S_a, Valid n n')
        have hDa_ne : D_a.Nonempty := by
          rcases hSane with ⟨n', hn'⟩
          rcases (Finset.mem_filter.mp hn').2 with ⟨n, hVn, hnd⟩
          exact ⟨n, Finset.mem_filter.mpr ⟨hVn.1, hnd, n', hn', hVn⟩⟩
        let n_min := D_a.min' hDa_ne
        have hn_min_mem := Finset.min'_mem D_a hDa_ne
        have hn_min_f := Finset.mem_filter.mp hn_min_mem
        have hn_min_b := hDE_b n_min (Finset.mem_filter.mp hn_min_f.1).1
        have hn_min_d : R_per + 1 < n_min + d := hn_min_f.2.1
        rcases hn_min_f.2.2 with ⟨n'_star, hn'_star_a, hV_star⟩
        have hn'_star_tail := (Finset.mem_filter.mp hn'_star_a).1
        have htb_star := htail_bound n'_star hn'_star_tail n_min hV_star
        let s_star := n_min + n'_star - (R_per + 1)
        have hn'_star_b : R_per < n'_star ∧ n'_star < s_star + d ∧ s_star + d ≤ s_max :=
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn'_star_tail).1).2.1,
            by dsimp only [s_star]; omega, by dsimp only [s_star]; omega⟩
        have hn'_star_lt : n'_star < z'.length :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn'_star_tail).1).1
        have hDa_nps : IsNPSIn z' 0 (z'.length - 1) (m + 1) D_a :=
          isNPSIn_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hDE_nps
        rcases isNPSIn_localize (m + 1) 0 (z'.length - 1) n_min R_per D_a
            (Nat.zero_le n_min) hn_min_b.2 (by omega) (by omega) hDa_nps
            (fun n hn => ⟨Finset.min'_le D_a n hn, (hDE_b n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2⟩) with
          ⟨F_loc, hF_loc_card, hF_loc_nps, hF_loc_sub⟩
        let u' := n_min + n'_star - R_per
        let v' := n'_star
        have hu'_b : R_per + 1 ≤ u' ∧ u' ≤ v' ∧ v' ≤ s_max ∧ v' < u' + d :=
          ⟨by omega, by omega, by omega, by omega⟩
        have hrev_R : listSlice z' u' (v' + 1) = (listSlice z' n_min (R_per + 1)).reverse := by
          have h1 : n_min + n'_star - n_min + 1 = v' + 1 := by omega
          rw [← h1]
          exact listSlice_reverse_of_pal hV_star.2.2.2.2.2.1 le_rfl (by omega) (by omega) hn'_star_lt
        let wrap : Finset ℕ → Finset ℕ := fun C =>
          let C' := C.image (fun n => n_min + n'_star - n)
          S_a.filter (fun n' => ∃ y' ∈ C', n' % d = y' % d)
        refine ⟨F_loc.image wrap, Finset.card_image_le.trans hF_loc_card, ?_, ?_⟩
        · intro E' hE'
          rcases Finset.mem_image.mp hE' with ⟨C, hCF, rfl⟩
          let C' := C.image (fun n => n_min + n'_star - n)
          have hC'_nps : IsNPSIn z' u' v' (m + 1) C' := by
            have hr := isNPSIn_reverse (m + 1) n_min R_per u' v' C hn_min_b.2 (by omega)
              hu'_b.2.1 hn'_star_lt (by omega) hrev_R (hF_loc_nps C hCF)
            have hEq : C.image (fun x => u' + R_per - x) = C' := by
              ext z
              simp only [C', Finset.mem_image]
              constructor
              · rintro ⟨x, hx, rfl⟩
                have hxb := (hF_loc_nps C hCF).1 x hx
                exact ⟨x, hx, by omega⟩
              · rintro ⟨x, hx, rfl⟩
                have hxb := (hF_loc_nps C hCF).1 x hx
                exact ⟨x, hx, by omega⟩
            rwa [hEq] at hr
          refine ⟨fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hx).1).1).1).1,
            fun x hx => ⟨Nat.zero_le x, by
              have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1
              omega⟩,
            fun _hne => ?_⟩
          refine ⟨d, R_per + 1, s_max, u', v', C', hd_pos, Nat.zero_le _, hs_max_ge, by omega,
            hu'_b.1, hu'_b.2.1, hu'_b.2.2.1, hu'_b.2.2.2, hper_smax, ?_, hC'_nps, ?_⟩
          · intro x hx
            have hxa := (Finset.mem_filter.mp hx).1
            have hxt := (Finset.mem_filter.mp hxa).1
            have hxS := (Finset.mem_filter.mp hxt).1
            rcases (Finset.mem_filter.mp hxa).2 with ⟨n, hVn, _⟩
            have htb := htail_bound x hxt n hVn
            exact ⟨(Finset.mem_filter.mp hxS).2.1, by omega⟩
          · intro x hx
            exact (Finset.mem_filter.mp hx).2
        · intro n' hn'
          rcases (Finset.mem_filter.mp hn').2 with ⟨n, hVn, hnd⟩
          have hn_a : n ∈ D_a := Finset.mem_filter.mpr ⟨hVn.1, hnd, n', hn', hVn⟩
          rcases Finset.mem_biUnion.mp (hF_loc_sub hn_a) with ⟨C, hCF, hnC⟩
          refine Finset.mem_biUnion.mpr ⟨wrap C, Finset.mem_image_of_mem wrap hCF,
            Finset.mem_filter.mpr ⟨hn', n_min + n'_star - n, Finset.mem_image_of_mem _ hnC, ?_⟩⟩
          have hmod_s : ((n + n' - (R_per + 1)) - R_per) % d = L' % d := hVn.2.2.2.2.2.2.2.2
          have hmod_star : (s_star - R_per) % d = L' % d := hV_star.2.2.2.2.2.2.2.2
          have hmod_ss : (n + n' - (R_per + 1)) % d = s_star % d := by
            have h1 : (n + n' - (R_per + 1)) - R_per ≡ s_star - R_per [MOD d] :=
              hmod_s.trans hmod_star.symm
            have h2 := h1.add_right R_per
            have h3 : n + n' - (R_per + 1) - R_per + R_per = n + n' - (R_per + 1) := by
              have := hVn.2.2.1; omega
            have h4 : s_star - R_per + R_per = s_star := by dsimp only [s_star]; omega
            rwa [h3, h4] at h2
          have hstep : n' + n ≡ (n_min + n'_star - n) + n [MOD d] := by
            have hn_b := hDE_b n (Finset.mem_filter.mp hVn.1).1
            have hn_le_sum : n ≤ n_min + n'_star := by
              have := htail_bound n' (Finset.mem_filter.mp hn').1 n hVn
              have := htb_star.1
              dsimp only [s_star] at *
              omega
            calc n' + n = (n + n' - (R_per + 1)) + (R_per + 1) := by have := hVn.2.2.1; omega
              _ ≡ s_star + (R_per + 1) [MOD d] := Nat.ModEq.add_right (R_per + 1) hmod_ss
              _ = n_min + n'_star := by dsimp only [s_star]; have := hV_star.2.2.1; omega
              _ = (n_min + n'_star - n) + n := by omega
          exact Nat.ModEq.add_right_cancel' n hstep
      · refine ⟨∅, by simp, by simp, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hSane]
        simp
    rcases hSa_cover with ⟨F_a, hFa_card, hFa_nps, hFa_sub⟩
    let D_b := D_far.filter (fun n => n + d ≤ R_per + 1 ∧ R_per + 1 < n + d + ξ₀)
    have hDb_cover : ∃ F_b : Finset (Finset ℕ), F_b.card ≤ 3 ^ (m + 1) * B_m ∧
        (∀ E' ∈ F_b, IsNPS z' (m + 2) E') ∧ PalStep z' D_b ⊆ F_b.biUnion id := by
      by_cases hDbne : D_b.Nonempty
      · let a := D_b.min' hDbne
        let b := D_b.max' hDbne
        have ha_mem := Finset.min'_mem D_b hDbne
        have hb_mem := Finset.max'_mem D_b hDbne
        have hab : a ≤ b := Finset.min'_le D_b b hb_mem
        have ha_f := (Finset.mem_filter.mp ha_mem).2
        have hb_f := (Finset.mem_filter.mp hb_mem).2
        have ha_b := hDE_b a (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).1
        have hb_b := hDE_b b (Finset.mem_filter.mp (Finset.mem_filter.mp hb_mem).1).1
        have ih_loc : ∀ A₁ B₁ A₂ B₂ (G : Finset ℕ),
            A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
            IsNPSIn z' A₁ B₁ m G → (∀ x ∈ G, A₂ ≤ x ∧ x ≤ B₂) →
            ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
              (∀ G' ∈ F, IsNPSIn z' A₂ B₂ m G') ∧ G ⊆ F.biUnion id :=
          fun A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6
        rcases shift_cover_window ih_loc hξ₀_pos hLu huv hvR (by omega) hv_xi hper₀ hE
          ha_b.1 hab hb_b.2 (by omega)
          (fun x hx => ⟨Finset.min'_le D_b x hx, Finset.le_max' D_b x hx⟩)
          (fun x hx => hDE_mod x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) with
          ⟨G_set, hG_card, hG_nps, hG_sub⟩
        have hG_full : ∀ G ∈ G_set, IsNPS z' m G := by
          intro G hG
          refine ⟨fun x hx => ?_, isNPSIn_widen (Nat.zero_le a) (by omega) (hG_nps G hG)⟩
          have hxb : a ≤ x ∧ x ≤ b := by
            cases m with
            | zero => exact (hG_nps G hG).1 x hx
            | succ m => exact (hG_nps G hG).1 x hx
          exact Finset.mem_range.mpr (by omega)
        choose F_G hFG_card hFG_nps hFG_sub using fun (G : Finset ℕ) (hG : G ∈ G_set) =>
          ih G (hG_full G hG)
        let F_all := G_set.attach.biUnion (fun ⟨G, hG⟩ => F_G G hG)
        refine ⟨F_all, ?_, ?_, ?_⟩
        · calc F_all.card ≤ ∑ x ∈ G_set.attach, (F_G x.1 x.2).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ G_set.attach, B_m := Finset.sum_le_sum fun x _ => hFG_card x.1 x.2
            _ = G_set.card * B_m := by simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
            _ ≤ 3 ^ (m + 1) * B_m := Nat.mul_le_mul_right _ hG_card
        · intro E' hE'
          simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE'
          rcases hE' with ⟨G, hGG, hE'G⟩
          have h1 := hFG_nps G hGG E' hE'G
          exact ⟨h1.1, isNPSIn_succ (by omega) h1.2⟩
        · intro n' hn'
          have hn'f := Finset.mem_filter.mp hn'
          rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
          rcases Finset.mem_biUnion.mp (hG_sub hnD) with ⟨G, hGG, hnG⟩
          have hn'_step : n' ∈ PalStep z' G :=
            Finset.mem_filter.mpr ⟨hn'f.1, n, hnG, hnn', hzn, hzn', hpal⟩
          rcases Finset.mem_biUnion.mp (hFG_sub G hGG hn'_step) with ⟨E', hE'G, hn'E'⟩
          refine Finset.mem_biUnion.mpr ⟨E', ?_, hn'E'⟩
          simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨G, hGG, hE'G⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hDbne]
        refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
        simp [PalStep] at hx
    rcases hDb_cover with ⟨F_b, hFb_card, hFb_nps, hFb_sub⟩
    refine ⟨F_max ∪ F_mid ∪ F_a ∪ F_b, ?_, ?_, ?_⟩
    · have h1 := Finset.card_union_le (F_max ∪ F_mid) F_a
      have h2 := Finset.card_union_le F_max F_mid
      have h3 := Finset.card_union_le (F_max ∪ F_mid ∪ F_a) F_b
      omega
    · intro E' hE'
      simp only [Finset.mem_union] at hE'
      rcases hE' with ((h | h) | h) | h
      · exact hF_max_nps E' h
      · exact hF_mid_nps E' h
      · exact hFa_nps E' h
      · exact hFb_nps E' h
    · intro n' hn'
      by_cases h1 : n' ∈ F_max.biUnion id
      · rcases Finset.mem_biUnion.mp h1 with ⟨E', hE', hn'E'⟩
        exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hE')), hn'E'⟩
      · by_cases h2 : n' ∈ F_mid.biUnion id
        · rcases Finset.mem_biUnion.mp h2 with ⟨E', hE', hn'E'⟩
          exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hE')), hn'E'⟩
        · have hn'_tail : n' ∈ S_tail_n' := Finset.mem_filter.mpr ⟨hn', h1, h2⟩
          have hn'f := Finset.mem_filter.mp hn'
          rcases hn'f.2.2 with ⟨n, hn_far, hsum, hzn, hzn', hpal, hsL', hper_s, hmod_s⟩
          have hV : Valid n n' := ⟨hn_far, hn', hsum, hzn, hzn', hpal, hsL', hper_s, hmod_s⟩
          have htb := htail_bound n' hn'_tail n hV
          by_cases hnd : R_per + 1 < n + d
          · have hn'_a : n' ∈ S_a := Finset.mem_filter.mpr ⟨hn'_tail, n, hV, hnd⟩
            rcases Finset.mem_biUnion.mp (hFa_sub hn'_a) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_right _ hE'), hn'E'⟩
          · have hn_b_mem : n ∈ D_b := Finset.mem_filter.mpr ⟨hn_far, by omega, by dsimp only at htb; omega⟩
            have hn_far_b := hDE_b n (Finset.mem_filter.mp hn_far).1
            have hnn' : n < n' := by omega
            have hn'_step : n' ∈ PalStep z' D_b :=
              Finset.mem_filter.mpr ⟨hn'f.1, n, hn_b_mem, hnn', hzn, hzn', hpal⟩
            rcases Finset.mem_biUnion.mp (hFb_sub hn'_step) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_right _ hE', hn'E'⟩
  · refine ⟨∅, by simp, by simp, fun n' hn' => ?_⟩
    exfalso
    have hn'f := Finset.mem_filter.mp hn'
    rcases hn'f.2.2 with ⟨n, hn_far, hsum, hzn, hzn', hpal, hsL', hper_s, hmod_s⟩
    have hV : Valid n n' := ⟨hn_far, hn', hsum, hzn, hzn', hpal, hsL', hper_s, hmod_s⟩
    have hn_b := hDE_b n (Finset.mem_filter.mp hn_far).1
    have hn'_lt : n' < z'.length := Finset.mem_range.mp hn'f.1
    exact hSs_ne ⟨n + n' - (R_per + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, n, n', hV, rfl⟩⟩

lemma nps_palStep_cover_minPer {α : Type} {z' : List (Option α)} {h m L_per R_per ξ₀ u v B_m : ℕ}
    {E D_E : Finset ℕ}
    (hz'_lo : ∀ i j, i < j → j ≤ z'.length → lowOrderCount (listSlice z' i j) ≤ h)
    (hLR : L_per ≤ R_per) (hRz : R_per < z'.length)
    (hW : listSlice z' L_per (R_per + 1) ≠ [])
    (hmin : ξ₀ = Nat.find (exists_period_self hW))
    (h3xi : 3 * ξ₀ ≤ R_per + 1 - L_per)
    (hmax_prol : R_per + 1 = z'.length ∨ ¬ HasPeriod (listSlice z' L_per (R_per + 2)) ξ₀)
    (hLu : L_per ≤ u) (huv : u ≤ v) (hvR : v ≤ R_per) (hv_xi : v < u + ξ₀)
    (hE : IsNPSIn z' u v m E)
    (hDE_nps : IsNPSIn z' 0 (z'.length - 1) (m + 1) D_E)
    (hDE_b : ∀ n ∈ D_E, L_per ≤ n ∧ n ≤ R_per)
    (hDE_mod : ∀ n ∈ D_E, ∃ y ∈ E, n % ξ₀ = y % ξ₀)
    (ih : ∀ C, IsNPS z' m C → ∃ F : Finset (Finset ℕ), F.card ≤ B_m ∧
      (∀ G ∈ F, IsNPS z' (m + 1) G) ∧ PalStep z' C ⊆ F.biUnion id) :
    ∃ F : Finset (Finset ℕ),
      F.card ≤ 1 + 3 * 3 ^ (m + 1) * B_m + 2 * 3 ^ (m + 1) * B_m + 3 ^ (m + 1) +
        h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) ∧
      (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ PalStep z' D_E ⊆ F.biUnion id := by
  have hper₀ : HasPeriod (listSlice z' L_per (R_per + 1)) ξ₀ := by
    rw [hmin]; exact Nat.find_spec (exists_period_self hW)
  rcases nps_palStep_case1 hLR hRz hW hmin h3xi hLu huv hvR hv_xi hE hDE_b hDE_mod with
    ⟨F₁, hF1_card, hF1_nps, hF1_sub⟩
  rcases nps_palStep_case2 hLR hRz hper₀ h3xi hLu huv hvR hv_xi hE hDE_b hDE_mod ih with
    ⟨F₂, hF2_card, hF2_nps, hF2_sub⟩
  by_cases htop : R_per + 1 = z'.length
  · refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
    · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
        _ ≤ 1 + 3 * 3 ^ (m + 1) * B_m := Nat.add_le_add hF1_card hF2_card
        _ ≤ 1 + 3 * 3 ^ (m + 1) * B_m + 2 * 3 ^ (m + 1) * B_m + 3 ^ (m + 1) +
            h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) := by
          exact Nat.le_add_right _ _ |>.trans' (Nat.le_add_right _ _) |>.trans'
            (Nat.le_add_right _ _)
    · intro E' hE'
      rcases Finset.mem_union.mp hE' with h | h
      · exact hF1_nps E' h
      · exact hF2_nps E' h
    · intro n' hn'
      have hn'f := Finset.mem_filter.mp hn'
      have hn'_R : n' ≤ R_per := by have := Finset.mem_range.mp hn'f.1; omega
      rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
      by_cases hxi : n + ξ₀ ≤ n'
      · have hn'_S1 : n' ∈ (Finset.range z'.length).filter (fun n' =>
            n' ≤ R_per ∧ ∃ n ∈ D_E, n + ξ₀ ≤ n' ∧ IsPal (listSlice z' n (n' + 1))) :=
          Finset.mem_filter.mpr ⟨hn'f.1, hn'_R, n, hnD, hxi, hpal⟩
        rcases Finset.mem_biUnion.mp (hF1_sub hn'_S1) with ⟨E', hE', hn'E'⟩
        exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ hE', hn'E'⟩
      · have hn'_S2 : n' ∈ (Finset.range z'.length).filter (fun n' =>
            n' ≤ R_per ∧ ∃ n ∈ D_E, n < n' ∧ n' < n + ξ₀ ∧
              z'[n]? = some none ∧ z'[n']? = some none ∧ IsPal (listSlice z' n (n' + 1))) :=
          Finset.mem_filter.mpr ⟨hn'f.1, hn'_R, n, hnD, hnn', by omega, hzn, hzn', hpal⟩
        rcases Finset.mem_biUnion.mp (hF2_sub hn'_S2) with ⟨E', hE', hn'E'⟩
        exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_right _ hE', hn'E'⟩
  · have hR_lt : R_per + 1 < z'.length := by omega
    have hnot : ¬ HasPeriod (listSlice z' L_per (R_per + 2)) ξ₀ :=
      Or.resolve_left hmax_prol htop
    rcases nps_palStep_case3_near hLR hRz hper₀ h3xi hLu huv hvR hv_xi hE hDE_b hDE_mod ih with
      ⟨F_near, hFn_card, hFn_nps, hFn_sub⟩
    rcases nps_palStep_case3A2 hLR hR_lt hW hmin h3xi hnot hLu huv hvR hv_xi hE hDE_b hDE_mod with
      ⟨F_3A, hF3A_card, hF3A_nps, hF3A_sub⟩
    let U := listSlice z' (R_per + 1) z'.length
    have hU_len : U.length = z'.length - (R_per + 1) := listSlice_length _ (by omega) le_rfl
    have hU_count : lowOrderCount U ≤ h := hz'_lo (R_per + 1) z'.length hR_lt le_rfl
    choose F_L hFL_card hFL_nps hFL_sub using fun (L' : ℕ) (hL' : L' ∈ lowOrderLengths U) =>
      nps_palStep_case3B2_one hLR hR_lt hW hmin h3xi hnot hLu huv hvR hv_xi hE hDE_nps hDE_b hDE_mod ih hL'
    let F_3B := (lowOrderLengths U).attach.biUnion (fun ⟨L', hL'⟩ => F_L L' hL')
    have hF3B_card : F_3B.card ≤ h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) := by
      calc F_3B.card
          ≤ ∑ x ∈ (lowOrderLengths U).attach, (F_L x.1 x.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ (lowOrderLengths U).attach, (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) :=
            Finset.sum_le_sum fun x _ => hFL_card x.1 x.2
        _ = (lowOrderLengths U).card * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) := by
            simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
        _ ≤ h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * B_m) := Nat.mul_le_mul_right _ hU_count
    refine ⟨F₁ ∪ F₂ ∪ F_near ∪ F_3A ∪ F_3B, ?_, ?_, ?_⟩
    · have c1 := Finset.card_union_le F₁ F₂
      have c2 := Finset.card_union_le (F₁ ∪ F₂) F_near
      have c3 := Finset.card_union_le (F₁ ∪ F₂ ∪ F_near) F_3A
      have c4 := Finset.card_union_le (F₁ ∪ F₂ ∪ F_near ∪ F_3A) F_3B
      omega
    · intro E' hE'
      simp only [Finset.mem_union] at hE'
      rcases hE' with (((hE' | hE') | hE') | hE') | hE'
      · exact hF1_nps E' hE'
      · exact hF2_nps E' hE'
      · exact hFn_nps E' hE'
      · exact hF3A_nps E' hE'
      · simp only [F_3B, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE'
        rcases hE' with ⟨L', hL', hEL⟩
        exact hFL_nps L' hL' E' hEL
    · intro n' hn'
      have hn'f := Finset.mem_filter.mp hn'
      have hn'_lt : n' < z'.length := Finset.mem_range.mp hn'f.1
      rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
      have hn_b := hDE_b n hnD
      by_cases hn'_R : n' ≤ R_per
      · by_cases hxi : n + ξ₀ ≤ n'
        · have hn'_S1 : n' ∈ (Finset.range z'.length).filter (fun n' =>
              n' ≤ R_per ∧ ∃ n ∈ D_E, n + ξ₀ ≤ n' ∧ IsPal (listSlice z' n (n' + 1))) :=
            Finset.mem_filter.mpr ⟨hn'f.1, hn'_R, n, hnD, hxi, hpal⟩
          rcases Finset.mem_biUnion.mp (hF1_sub hn'_S1) with ⟨E', hE', hn'E'⟩
          exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hE'))), hn'E'⟩
        · have hn'_S2 : n' ∈ (Finset.range z'.length).filter (fun n' =>
              n' ≤ R_per ∧ ∃ n ∈ D_E, n < n' ∧ n' < n + ξ₀ ∧
                z'[n]? = some none ∧ z'[n']? = some none ∧ IsPal (listSlice z' n (n' + 1))) :=
            Finset.mem_filter.mpr ⟨hn'f.1, hn'_R, n, hnD, hnn', by omega, hzn, hzn', hpal⟩
          rcases Finset.mem_biUnion.mp (hF2_sub hn'_S2) with ⟨E', hE', hn'E'⟩
          exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hE'))), hn'E'⟩
      · have hn'_gt : R_per < n' := Nat.lt_of_not_le hn'_R
        by_cases hnear : R_per < n + 2 * ξ₀
        · have hn'_step : n' ∈ PalStep z' (D_E.filter (fun x => R_per < x + 2 * ξ₀)) :=
            Finset.mem_filter.mpr ⟨hn'f.1, n, Finset.mem_filter.mpr ⟨hnD, hnear⟩, hnn', hzn, hzn', hpal⟩
          rcases Finset.mem_biUnion.mp (hFn_sub hn'_step) with ⟨E', hE', hn'E'⟩
          exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hE')), hn'E'⟩
        · have hfar : n + 2 * ξ₀ ≤ R_per := Nat.le_of_not_lt hnear
          by_cases h3A : n + n' ≤ 2 * R_per + 1
          · have hn'_xi := far_pal_gt_R_plus_xi hLR hR_lt hper₀ hnot ⟨hn_b.1, hfar⟩ hn'_lt hn'_gt hpal
            have hn'_S3 : n' ∈ (Finset.range z'.length).filter (fun n' =>
                R_per + 1 + ξ₀ ≤ n' ∧ ∃ n ∈ D_E, n + n' ≤ 2 * R_per + 1 ∧
                  IsPal (listSlice z' n (n' + 1))) :=
              Finset.mem_filter.mpr ⟨hn'f.1, hn'_xi, n, hnD, h3A, hpal⟩
            rcases Finset.mem_biUnion.mp (hF3A_sub hn'_S3) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_right _ hE'), hn'E'⟩
          · have h3B : 2 * R_per + 2 ≤ n + n' := by omega
            let s := n + n' - (R_per + 1)
            have hs_b : R_per + 1 ≤ s ∧ s < n' := ⟨by omega, by omega⟩
            let q := listSlice z' (R_per + 1) (s + 1)
            have hq_len : q.length = s + 1 - (R_per + 1) := listSlice_length _ (by omega) (by omega)
            have hq_ne : q ≠ [] := by rw [← List.length_pos_iff_ne_nil, hq_len]; omega
            have hq_pal : IsPal q := by
              have ha : n + n' - s = R_per + 1 := by omega
              have hb : n + n' - (R_per + 1) + 1 = s + 1 := by omega
              have heq := listSlice_reverse_of_pal (L := R_per + 1) (R := s) hpal
                (by omega) (by omega) (by omega) hn'_lt
              rw [ha, hb] at heq
              exact heq.symm
            rcases lowOrder_reduction_mod q.length q le_rfl hq_ne hq_pal with
              ⟨L', hL'_mem, hL'_le, hL'_mod, hne_q, hL'_d⟩
            have hq_take_U : ∀ k, k ≤ s - R_per → q.take k = U.take k := by
              intro k hk
              simp only [q, U, listSlice, List.take_take]
              congr 1; omega
            have hL'_U : L' ∈ lowOrderLengths U := by
              simp only [lowOrderLengths, Finset.mem_filter, Finset.mem_Icc] at hL'_mem ⊢
              refine ⟨⟨hL'_mem.1.1, by rw [hU_len]; rw [hq_len] at hL'_mem; omega⟩, ?_⟩
              rw [← hq_take_U L' (by rw [hq_len] at hL'_le; omega)]
              exact hL'_mem.2
            have htake_eq : U.take L' = q.take L' :=
              (hq_take_U L' (by rw [hq_len] at hL'_le; omega)).symm
            have hne_UL : U.take L' ≠ [] := by rwa [htake_eq]
            have hd_eq : Nat.find (exists_period_self hne_UL) = Nat.find (exists_period_self hq_ne) := by
              rw [← hL'_d]
              apply le_antisymm
              · have hspec : HasPeriod (q.take L') (Nat.find (exists_period_self hne_q)) :=
                  Nat.find_spec (exists_period_self hne_q)
                have hspec' : HasPeriod (U.take L') (Nat.find (exists_period_self hne_q)) := by
                  simpa only [htake_eq] using hspec
                exact Nat.find_le hspec'
              · have hspec : HasPeriod (U.take L') (Nat.find (exists_period_self hne_UL)) :=
                  Nat.find_spec (exists_period_self hne_UL)
                have hspec' : HasPeriod (q.take L') (Nat.find (exists_period_self hne_UL)) := by
                  simpa only [htake_eq] using hspec
                exact Nat.find_le hspec'
            have hn'_SL : n' ∈ (Finset.range z'.length).filter (fun n' =>
                R_per < n' ∧ ∃ n ∈ D_E.filter (fun x => x + 2 * ξ₀ ≤ R_per),
                  2 * R_per + 2 ≤ n + n' ∧ z'[n]? = some none ∧ z'[n']? = some none ∧
                  IsPal (listSlice z' n (n' + 1)) ∧
                  let s := n + n' - (R_per + 1)
                  R_per + L' ≤ s ∧
                    HasPeriod (listSlice z' (R_per + 1) (s + 1)) (Nat.find (exists_period_self hne_UL)) ∧
                    (s - R_per) % (Nat.find (exists_period_self hne_UL)) =
                      L' % (Nat.find (exists_period_self hne_UL))) := by
              refine Finset.mem_filter.mpr ⟨hn'f.1, hn'_gt, n, Finset.mem_filter.mpr ⟨hnD, hfar⟩,
                h3B, hzn, hzn', hpal, by rw [hq_len] at hL'_le; omega,
                by rw [hd_eq]; exact Nat.find_spec (exists_period_self hq_ne),
                ?_⟩
              rw [hd_eq, show n + n' - (R_per + 1) - R_per = q.length by rw [hq_len]; dsimp only [s]; omega]
              exact hL'_mod
            rcases Finset.mem_biUnion.mp (hFL_sub L' hL'_U hn'_SL) with ⟨E', hE', hn'E'⟩
            refine Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_right _ ?_, hn'E'⟩
            simp only [F_3B, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨L', hL'_U, hE'⟩

lemma step_ratio_bound (k : ℕ) (hk : 1 ≤ k) :
    ∀ j ≤ k, ∀ x, 2 * k ≤ x → (x + 1) ^ j * (2 * k - j) ≤ 2 * k * x ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ x _
    simp
  | succ j ih =>
    intro hj x hx
    have ihj := ih (by omega) x hx
    have hmul : (x + 1) * (2 * k - (j + 1)) ≤ x * (2 * k - j) := by
      zify [show j + 1 ≤ 2 * k by omega, show j ≤ 2 * k by omega]
      linarith
    calc (x + 1) ^ (j + 1) * (2 * k - (j + 1))
        = (x + 1) ^ j * ((x + 1) * (2 * k - (j + 1))) := by ring
      _ ≤ (x + 1) ^ j * (x * (2 * k - j)) := Nat.mul_le_mul_left _ hmul
      _ = ((x + 1) ^ j * (2 * k - j)) * x := by ring
      _ ≤ (2 * k * x ^ j) * x := Nat.mul_le_mul_right _ ihj
      _ = 2 * k * x ^ (j + 1) := by ring

lemma succ_pow_le_two_mul_pow {k x : ℕ} (hk : 1 ≤ k) (hx : 2 * k ≤ x) :
    (x + 1) ^ k ≤ 2 * x ^ k := by
  have h := step_ratio_bound k hk k le_rfl x hx
  have h2k : 2 * k - k = k := by omega
  rw [h2k] at h
  have h' : (x + 1) ^ k * k ≤ (2 * x ^ k) * k := by
    calc (x + 1) ^ k * k ≤ 2 * k * x ^ k := h
      _ = (2 * x ^ k) * k := by ring
  exact Nat.le_of_mul_le_mul_right h' hk

lemma exists_poly_lt_two_pow :
    ∀ (M D : ℕ), ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h, h₀ ≤ h → M * h ^ D < 2 ^ ((h + 1) / 2 - 1) := by
  intro M D
  let K₀ := M * 4 ^ D
  let k := D + 1
  have hk_pos : 1 ≤ k := by omega
  let C₁ := (2 * k) ^ k
  have hC₁_pos : 1 ≤ C₁ := Nat.one_le_pow k (2 * k) (by omega)
  have hshift : ∀ t : ℕ, (2 * k + t) ^ k ≤ C₁ * 2 ^ t := by
    intro t
    induction t with
    | zero => simp [C₁]
    | succ t ih =>
      calc (2 * k + (t + 1)) ^ k = ((2 * k + t) + 1) ^ k := by ring_nf
        _ ≤ 2 * (2 * k + t) ^ k := succ_pow_le_two_mul_pow hk_pos (by omega)
        _ ≤ 2 * (C₁ * 2 ^ t) := Nat.mul_le_mul_left 2 ih
        _ = C₁ * 2 ^ (t + 1) := by rw [pow_succ]; ring
  have hbound_x : ∀ x, 2 * k ≤ x → x ^ k ≤ C₁ * 2 ^ x := by
    intro x hx
    have hx_eq : 2 * k + (x - 2 * k) = x := by omega
    calc x ^ k = (2 * k + (x - 2 * k)) ^ k := by rw [hx_eq]
      _ ≤ C₁ * 2 ^ (x - 2 * k) := hshift (x - 2 * k)
      _ ≤ C₁ * 2 ^ x := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (by omega))
  let x₀ := max (2 * k) (K₀ * C₁ + 1)
  have hx₀_pos : 1 ≤ x₀ := by omega
  refine ⟨2 * x₀ + 2, by omega, fun h hh => ?_⟩
  let y := (h + 1) / 2 - 1
  have hy_ge : x₀ ≤ y := by omega
  have hy_pos : 1 ≤ y := by omega
  have hh_le_4y : h ≤ 4 * y := by omega
  have hpow_le : M * h ^ D ≤ K₀ * y ^ D := by
    calc M * h ^ D ≤ M * (4 * y) ^ D := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hh_le_4y D)
      _ = M * (4 ^ D * y ^ D) := by rw [Nat.mul_pow]
      _ = K₀ * y ^ D := by ring
  have hK₀_lt_y : K₀ * C₁ < y := by omega
  have hmul_lt : K₀ * C₁ * y ^ D < y ^ k := by
    have hyD_pos : 0 < y ^ D := Nat.pow_pos hy_pos
    calc K₀ * C₁ * y ^ D < y * y ^ D := Nat.mul_lt_mul_of_pos_right hK₀_lt_y hyD_pos
      _ = y ^ (D + 1) := by rw [pow_succ']
  have h_le_C1 : y ^ k ≤ C₁ * 2 ^ y := hbound_x y (by omega)
  have hC1_lt : C₁ * (K₀ * y ^ D) < C₁ * 2 ^ y := by
    calc C₁ * (K₀ * y ^ D) = K₀ * C₁ * y ^ D := by ring
      _ < y ^ k := hmul_lt
      _ ≤ C₁ * 2 ^ y := h_le_C1
  have hK₀_lt_2y : K₀ * y ^ D < 2 ^ y := Nat.lt_of_mul_lt_mul_left hC1_lt
  exact lt_of_le_of_lt hpow_le hK₀_lt_2y

lemma poly_bound_add {f₁ f₂ : ℕ → ℕ}
    (h₁ : ∃ A₁ d₁, ∀ h, 1 ≤ h → f₁ h ≤ A₁ * h ^ d₁)
    (h₂ : ∃ A₂ d₂, ∀ h, 1 ≤ h → f₂ h ≤ A₂ * h ^ d₂) :
    ∃ A d, ∀ h, 1 ≤ h → f₁ h + f₂ h ≤ A * h ^ d := by
  rcases h₁ with ⟨A₁, d₁, hf₁⟩
  rcases h₂ with ⟨A₂, d₂, hf₂⟩
  refine ⟨A₁ + A₂, d₁ + d₂, fun h hh => ?_⟩
  have hp1 : h ^ d₁ ≤ h ^ (d₁ + d₂) := Nat.pow_le_pow_right hh (by omega)
  have hp2 : h ^ d₂ ≤ h ^ (d₁ + d₂) := Nat.pow_le_pow_right hh (by omega)
  calc f₁ h + f₂ h ≤ A₁ * h ^ d₁ + A₂ * h ^ d₂ := Nat.add_le_add (hf₁ h hh) (hf₂ h hh)
    _ ≤ A₁ * h ^ (d₁ + d₂) + A₂ * h ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left A₁ hp1) (Nat.mul_le_mul_left A₂ hp2)
    _ = (A₁ + A₂) * h ^ (d₁ + d₂) := by ring

lemma poly_bound_mul {f₁ f₂ : ℕ → ℕ}
    (h₁ : ∃ A₁ d₁, ∀ h, 1 ≤ h → f₁ h ≤ A₁ * h ^ d₁)
    (h₂ : ∃ A₂ d₂, ∀ h, 1 ≤ h → f₂ h ≤ A₂ * h ^ d₂) :
    ∃ A d, ∀ h, 1 ≤ h → f₁ h * f₂ h ≤ A * h ^ d := by
  rcases h₁ with ⟨A₁, d₁, hf₁⟩
  rcases h₂ with ⟨A₂, d₂, hf₂⟩
  refine ⟨A₁ * A₂, d₁ + d₂, fun h hh => ?_⟩
  calc f₁ h * f₂ h ≤ (A₁ * h ^ d₁) * (A₂ * h ^ d₂) := Nat.mul_le_mul (hf₁ h hh) (hf₂ h hh)
    _ = (A₁ * A₂) * h ^ (d₁ + d₂) := by rw [pow_add]; ring

lemma palCoverBound_poly :
    ∀ m, ∃ A d, ∀ h, 1 ≤ h → palCoverBound h m ≤ A * h ^ d := by
  intro m
  induction m with
  | zero =>
    exact ⟨1, 1, fun h _ => by simp [palCoverBound]⟩
  | succ m ih =>
    have hc : ∀ c : ℕ, ∃ A d, ∀ h, 1 ≤ h → c ≤ A * h ^ d := fun c => ⟨c, 0, fun _ _ => by simp⟩
    have hh : ∃ A d, ∀ h, 1 ≤ h → h ≤ A * h ^ d := ⟨1, 1, fun h _ => by simp⟩
    have h1 := poly_bound_mul (hc (3 * 3 ^ (m + 1))) ih
    have h2 := poly_bound_mul (hc (2 * 3 ^ (m + 1))) ih
    have h3 := poly_bound_mul hh (poly_bound_add (hc (3 * 3 ^ (m + 1)))
      (poly_bound_mul (hc (3 ^ (m + 1))) ih))
    have hsum := poly_bound_add (poly_bound_add (poly_bound_add (hc 1) h1)
      (poly_bound_add h2 (hc (3 ^ (m + 1))))) h3
    simpa [palCoverBound, Nat.add_assoc] using
      poly_bound_add (poly_bound_mul (hc (compBound m)) hsum) h1

/-- Covering bound for a single `PalStep` on an NPS cluster. -/
theorem nps_palStep_cover :
    ∃ (B : ℕ → ℕ → ℕ),
      (∀ m, ∃ A d, ∀ h, 1 ≤ h → B h m ≤ A * h ^ d) ∧
      ∀ (α : Type) (z' : List (Option α)) (h : ℕ),
        1 ≤ h →
        (∀ i (hi : i < z'.length), z'[i] = none ↔ Even i) →
        Odd z'.length →
        (∀ i j, i < j → j ≤ z'.length → lowOrderCount (listSlice z' i j) ≤ h) →
        ∀ (m : ℕ) (D : Finset ℕ),
          IsNPS z' m D →
          ∃ F : Finset (Finset ℕ), F.card ≤ B h m ∧
            (∀ E ∈ F, IsNPS z' (m + 1) E) ∧
            PalStep z' D ⊆ F.biUnion id := by
  refine ⟨palCoverBound, palCoverBound_poly, ?_⟩
  intro α z' h _hh _hz'_none _hz'_odd hz'_lo m
  induction m with
  | zero =>
    intro D hD
    exact nps_palStep_cover_zero z' h hz'_lo D hD
  | succ m ih =>
    intro D hD
    by_cases hne : D.Nonempty
    · rcases hD.2.2 hne with
        ⟨ξ, L, R, L₀, R₀, D₀, hξ, _h0L, hLR, hRB, hLL0, hL0R0, hR0R, hR0_xi, hper, hD_LR, hD0, hmod⟩
      have hRz : R < z'.length := by
        rcases hne with ⟨x₀, hx₀⟩
        have hx0_lt : x₀ < z'.length := Finset.mem_range.mp (hD.1 hx₀)
        omega
      by_cases hshort : R + 1 - L < 3 * ξ
      · let win : ℕ → Finset ℕ := fun k => D.filter (fun n => L + k * ξ ≤ n ∧ n < L + (k + 1) * ξ)
        have cover_win : ∀ k < 3,
            ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ (m + 1) * palCoverBound h m ∧
              (∀ E ∈ F, IsNPS z' (m + 2) E) ∧ PalStep z' (win k) ⊆ F.biUnion id := by
          intro k _hk
          let Wk := win k
          by_cases hWne : Wk.Nonempty
          · let a := Wk.min' hWne
            let b := Wk.max' hWne
            have ha_mem := Finset.min'_mem Wk hWne
            have hb_mem := Finset.max'_mem Wk hWne
            have hab : a ≤ b := Finset.min'_le Wk b hb_mem
            have ha_LR := hD_LR a (Finset.mem_filter.mp ha_mem).1
            have hb_LR := hD_LR b (Finset.mem_filter.mp hb_mem).1
            have ha_f := (Finset.mem_filter.mp ha_mem).2
            have hb_f := (Finset.mem_filter.mp hb_mem).2
            have hk_expand : (k + 1) * ξ = k * ξ + ξ := by ring
            rw [hk_expand] at ha_f hb_f
            have ih_loc : ∀ A₁ B₁ A₂ B₂ (G : Finset ℕ),
                A₁ ≤ A₂ → A₂ ≤ B₂ → B₂ ≤ B₁ → B₁ < z'.length →
                IsNPSIn z' A₁ B₁ m G → (∀ x ∈ G, A₂ ≤ x ∧ x ≤ B₂) →
                ∃ F : Finset (Finset ℕ), F.card ≤ 3 ^ m ∧
                  (∀ G' ∈ F, IsNPSIn z' A₂ B₂ m G') ∧ G ⊆ F.biUnion id :=
              fun A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6 => isNPSIn_localize m A₁ B₁ A₂ B₂ G h1 h2 h3 h4 h5 h6
            rcases shift_cover_window ih_loc hξ hLL0 hL0R0 hR0R hRz hR0_xi hper hD0
              ha_LR.1 hab hb_LR.2 (by omega)
              (fun x hx => ⟨Finset.min'_le Wk x hx, Finset.le_max' Wk x hx⟩)
              (fun x hx => hmod x (Finset.mem_filter.mp hx).1) with
              ⟨G_set, hG_card, hG_nps, hG_sub⟩
            have hG_full : ∀ G ∈ G_set, IsNPS z' m G := by
              intro G hG
              refine ⟨fun x hx => ?_, isNPSIn_widen (Nat.zero_le a) (by omega) (hG_nps G hG)⟩
              have hxb : a ≤ x ∧ x ≤ b := by
                cases m with
                | zero => exact (hG_nps G hG).1 x hx
                | succ m => exact (hG_nps G hG).1 x hx
              exact Finset.mem_range.mpr (by omega)
            choose F_G hFG_card hFG_nps hFG_sub using fun (G : Finset ℕ) (hG : G ∈ G_set) =>
              ih G (hG_full G hG)
            let F_all := G_set.attach.biUnion (fun ⟨G, hG⟩ => F_G G hG)
            refine ⟨F_all, ?_, ?_, ?_⟩
            · calc F_all.card ≤ ∑ x ∈ G_set.attach, (F_G x.1 x.2).card := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ G_set.attach, palCoverBound h m :=
                    Finset.sum_le_sum fun x _ => hFG_card x.1 x.2
                _ = G_set.card * palCoverBound h m := by
                    simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
                _ ≤ 3 ^ (m + 1) * palCoverBound h m := Nat.mul_le_mul_right _ hG_card
            · intro E' hE'
              simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE'
              rcases hE' with ⟨G, hGG, hE'G⟩
              have h1 := hFG_nps G hGG E' hE'G
              exact ⟨h1.1, isNPSIn_succ (by omega) h1.2⟩
            · intro n' hn'
              have hn'f := Finset.mem_filter.mp hn'
              rcases hn'f.2 with ⟨n, hnW, hnn', hzn, hzn', hpal⟩
              rcases Finset.mem_biUnion.mp (hG_sub hnW) with ⟨G, hGG, hnG⟩
              have hn'_step : n' ∈ PalStep z' G :=
                Finset.mem_filter.mpr ⟨hn'f.1, n, hnG, hnn', hzn, hzn', hpal⟩
              rcases Finset.mem_biUnion.mp (hFG_sub G hGG hn'_step) with ⟨E', hE'G, hn'E'⟩
              refine Finset.mem_biUnion.mpr ⟨E', ?_, hn'E'⟩
              simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨G, hGG, hE'G⟩
          · refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
            change x ∈ PalStep z' Wk at hx
            rw [Finset.not_nonempty_iff_eq_empty.mp hWne] at hx
            simp [PalStep] at hx
        rcases cover_win 0 (by omega) with ⟨F0, hF0_c, hF0_n, hF0_s⟩
        rcases cover_win 1 (by omega) with ⟨F1, hF1_c, hF1_n, hF1_s⟩
        rcases cover_win 2 (by omega) with ⟨F2, hF2_c, hF2_n, hF2_s⟩
        refine ⟨F0 ∪ F1 ∪ F2, ?_, ?_, ?_⟩
        · calc (F0 ∪ F1 ∪ F2).card
              ≤ (F0 ∪ F1).card + F2.card := Finset.card_union_le _ _
            _ ≤ F0.card + F1.card + F2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ 3 * 3 ^ (m + 1) * palCoverBound h m := by linarith
            _ ≤ palCoverBound h (m + 1) := by simp only [palCoverBound]; exact Nat.le_add_left _ _
        · intro E' hE'
          simp only [Finset.mem_union] at hE'
          rcases hE' with (h | h) | h
          · exact hF0_n E' h
          · exact hF1_n E' h
          · exact hF2_n E' h
        · intro n' hn'
          have hn'f := Finset.mem_filter.mp hn'
          rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
          have hn_LR := hD_LR n hnD
          let k := (n - L) / ξ
          have hk_lt : k < 3 := by
            have h1 : n - L < ξ * 3 := by omega
            exact Nat.div_lt_of_lt_mul h1
          have hn_win : n ∈ win k := by
            refine Finset.mem_filter.mpr ⟨hnD, ?_, ?_⟩
            · have hdm := Nat.div_mul_le_self (n - L) ξ
              dsimp only [k]; omega
            · have hdm := Nat.div_add_mod (n - L) ξ
              have hml := Nat.mod_lt (n - L) hξ
              have hlt_mul : n - L < ((n - L) / ξ + 1) * ξ := by
                rw [Nat.add_mul, one_mul, Nat.mul_comm ((n - L) / ξ) ξ]
                omega
              dsimp only [k]; omega
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 :=
            (show ∀ m : ℕ, m < 3 → m = 0 ∨ m = 1 ∨ m = 2 by omega) k hk_lt
          rcases hk_cases with hk0 | hk1 | hk2
          · have hn'_win : n' ∈ PalStep z' (win 0) :=
              Finset.mem_filter.mpr ⟨hn'f.1, n, by rwa [← hk0], hnn', hzn, hzn', hpal⟩
            rcases Finset.mem_biUnion.mp (hF0_s hn'_win) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_left _ hE'), hn'E'⟩
          · have hn'_win : n' ∈ PalStep z' (win 1) :=
              Finset.mem_filter.mpr ⟨hn'f.1, n, by rwa [← hk1], hnn', hzn, hzn', hpal⟩
            rcases Finset.mem_biUnion.mp (hF1_s hn'_win) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_left _ (Finset.mem_union_right _ hE'), hn'E'⟩
          · have hn'_win : n' ∈ PalStep z' (win 2) :=
              Finset.mem_filter.mpr ⟨hn'f.1, n, by rwa [← hk2], hnn', hzn, hzn', hpal⟩
            rcases Finset.mem_biUnion.mp (hF2_s hn'_win) with ⟨E', hE', hn'E'⟩
            exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_union_right _ hE', hn'E'⟩
      · have h3xi : 3 * ξ ≤ R + 1 - L := Nat.le_of_not_lt hshort
        rcases exists_max_right_prolongation hLR hRz hper with
          ⟨R_per, hR_per, hR_per_lt, hper_R, hmax_prol⟩
        let W := listSlice z' L (R_per + 1)
        have hW : W ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, listSlice_length _ (by omega) (by omega)]
          omega
        set ξ₀ := Nat.find (exists_period_self hW)
        have hper₀ : HasPeriod W ξ₀ := Nat.find_spec (exists_period_self hW)
        have hmin₀ : ∀ d' < ξ₀, ¬ HasPeriod W d' := fun d' hd' => Nat.find_min (exists_period_self hW) hd'
        have hξ₀_pos : 0 < ξ₀ := hper₀.1
        have hξ₀_le : ξ₀ ≤ ξ := Nat.find_le hper_R
        have hW_len : W.length = R_per + 1 - L := listSlice_length _ (by omega) (by omega)
        have hfw := fine_wilf hper_R hper₀ (by
          rw [hW_len]; have := Nat.gcd_pos_of_pos_right ξ hξ₀_pos; omega)
        set g := Nat.gcd ξ ξ₀
        have hg_dvd0 : g ∣ ξ₀ := Nat.gcd_dvd_right ξ ξ₀
        have hg_dvd1 : g ∣ ξ := Nat.gcd_dvd_left ξ ξ₀
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right ξ hξ₀_pos
        have hle_g : ξ₀ ≤ g := by
          by_contra hlt
          exact hmin₀ g (Nat.lt_of_not_le hlt) hfw
        have hg_eq : g = ξ₀ := by
          rcases hg_dvd0 with ⟨c, hc⟩
          have : c = 1 := by nlinarith
          subst this; omega
        have hdvd : ξ₀ ∣ ξ := hg_eq ▸ hg_dvd1
        have hmax_prol0 : R_per + 1 = z'.length ∨ ¬ HasPeriod (listSlice z' L (R_per + 2)) ξ₀ := by
          rcases hmax_prol with htop | hnot
          · exact Or.inl htop
          · right
            intro hper_next
            apply hnot
            rcases hdvd with ⟨k, hk⟩
            have hk_pos : 0 < k := by
              by_contra h0
              have : k = 0 := by omega
              subst this; simp at hk; omega
            have hmult := hasPeriod_multiple hper_next k hk_pos
            rwa [Nat.mul_comm, ← hk] at hmult
        rcases mod_compress_nps (by omega) hR_per_lt rfl m L₀ R₀ D₀ hLL0 hL0R0 (by omega) hD0 with
          ⟨F_comp, hFc_card, hFc_nps, hFc_mod⟩
        let mkDE : Finset ℕ → Finset ℕ := fun E => D.filter (fun n => ∃ y ∈ E, n % ξ₀ = y % ξ₀)
        have hminPer_E : ∀ E ∈ F_comp,
            ∃ F : Finset (Finset ℕ),
              F.card ≤ 1 + 3 * 3 ^ (m + 1) * palCoverBound h m +
                2 * 3 ^ (m + 1) * palCoverBound h m + 3 ^ (m + 1) +
                h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * palCoverBound h m) ∧
              (∀ E' ∈ F, IsNPS z' (m + 2) E') ∧ PalStep z' (mkDE E) ⊆ F.biUnion id := by
          intro E hEF
          rcases hFc_nps E hEF with ⟨u, v, hLu, huv, hvR, hv_xi, hE_nps⟩
          have hDE_nps : IsNPSIn z' 0 (z'.length - 1) (m + 1) (mkDE E) :=
            isNPSIn_subset (Finset.filter_subset _ _) hD.2
          have hDE_b : ∀ n ∈ mkDE E, L ≤ n ∧ n ≤ R_per := by
            intro n hn
            have := hD_LR n (Finset.mem_filter.mp hn).1
            omega
          have hDE_mod : ∀ n ∈ mkDE E, ∃ y ∈ E, n % ξ₀ = y % ξ₀ := fun n hn =>
            (Finset.mem_filter.mp hn).2
          exact nps_palStep_cover_minPer hz'_lo (by omega) hR_per_lt hW rfl (by omega)
            hmax_prol0 hLu huv hvR hv_xi hE_nps hDE_nps hDE_b hDE_mod ih
        choose F_E hFE_card hFE_nps hFE_sub using hminPer_E
        let F_all := F_comp.attach.biUnion (fun ⟨E, hE⟩ => F_E E hE)
        refine ⟨F_all, ?_, ?_, ?_⟩
        · calc F_all.card ≤ ∑ x ∈ F_comp.attach, (F_E x.1 x.2).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ F_comp.attach, (1 + 3 * 3 ^ (m + 1) * palCoverBound h m +
                  2 * 3 ^ (m + 1) * palCoverBound h m + 3 ^ (m + 1) +
                  h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * palCoverBound h m)) :=
                Finset.sum_le_sum fun x _ => hFE_card x.1 x.2
            _ = F_comp.card * (1 + 3 * 3 ^ (m + 1) * palCoverBound h m +
                  2 * 3 ^ (m + 1) * palCoverBound h m + 3 ^ (m + 1) +
                  h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * palCoverBound h m)) := by
                simp [Finset.sum_const, smul_eq_mul, Finset.card_attach]
            _ ≤ compBound m * (1 + 3 * 3 ^ (m + 1) * palCoverBound h m +
                  2 * 3 ^ (m + 1) * palCoverBound h m + 3 ^ (m + 1) +
                  h * (3 * 3 ^ (m + 1) + 3 ^ (m + 1) * palCoverBound h m)) :=
                Nat.mul_le_mul_right _ hFc_card
            _ ≤ palCoverBound h (m + 1) := by simp only [palCoverBound]; omega
        · intro E' hE'
          simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE'
          rcases hE' with ⟨E, hEF, hE'E⟩
          exact hFE_nps E hEF E' hE'E
        · intro n' hn'
          have hn'f := Finset.mem_filter.mp hn'
          rcases hn'f.2 with ⟨n, hnD, hnn', hzn, hzn', hpal⟩
          rcases hmod n hnD with ⟨y₀, hy₀D0, hny₀⟩
          rcases hFc_mod y₀ hy₀D0 with ⟨E, hEF, y, hyE, hy₀y⟩
          have hny : n % ξ₀ = y % ξ₀ := by
            have h1 : n % ξ₀ = y₀ % ξ₀ := by
              rw [← Nat.mod_mod_of_dvd n hdvd, hny₀, Nat.mod_mod_of_dvd y₀ hdvd]
            exact h1.trans hy₀y
          have hn_DE : n ∈ mkDE E := Finset.mem_filter.mpr ⟨hnD, y, hyE, hny⟩
          have hn'_step : n' ∈ PalStep z' (mkDE E) :=
            Finset.mem_filter.mpr ⟨hn'f.1, n, hn_DE, hnn', hzn, hzn', hpal⟩
          rcases Finset.mem_biUnion.mp (hFE_sub E hEF hn'_step) with ⟨E', hE'E, hn'E'⟩
          refine Finset.mem_biUnion.mpr ⟨E', ?_, hn'E'⟩
          simp only [F_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨E, hEF, hE'E⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
      simp [PalStep] at hx

def BProd (B : ℕ → ℕ → ℕ) (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => BProd B h m * B h m

lemma BProd_poly {B : ℕ → ℕ → ℕ}
    (hB : ∀ m, ∃ A d, ∀ h, 1 ≤ h → B h m ≤ A * h ^ d) :
    ∀ m, ∃ A d, ∀ h, 1 ≤ h → BProd B h m ≤ A * h ^ d := by
  intro m
  induction m with
  | zero => exact ⟨1, 0, fun h _ => by simp [BProd]⟩
  | succ m ih => exact poly_bound_mul ih (hB m)

lemma npsBound_poly :
    ∀ m, ∃ A d, ∀ h, 1 ≤ h → npsBound m ≤ A * h ^ d := fun m =>
  ⟨npsBound m, 0, fun _ _ => by simp⟩

lemma V_nps_cover {α : Type} (z' : List (Option α)) (h : ℕ) (_hh : 1 ≤ h)
    (_hz'_none : ∀ i (hi : i < z'.length), z'[i] = none ↔ Even i)
    (hz'_odd : Odd z'.length)
    (_hz'_lo : ∀ i j, i < j → j ≤ z'.length → lowOrderCount (listSlice z' i j) ≤ h)
    (B : ℕ → ℕ → ℕ)
    (hstep : ∀ m D, IsNPS z' m D → ∃ F : Finset (Finset ℕ), F.card ≤ B h m ∧
      (∀ E ∈ F, IsNPS z' (m + 1) E) ∧ PalStep z' D ⊆ F.biUnion id) :
    ∀ m, ∃ F : Finset (Finset ℕ), F.card ≤ BProd B h m ∧
      (∀ E ∈ F, IsNPS z' m E) ∧ V z' m ⊆ F.biUnion id := by
  intro m
  induction m with
  | zero =>
    have h0_lt : 0 < z'.length := by rcases hz'_odd with ⟨r, hr⟩; omega
    refine ⟨{{0}}, by simp [BProd], ?_, ?_⟩
    · intro E hE
      simp only [Finset.mem_singleton] at hE
      subst hE
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_range.mpr h0_lt
      · refine ⟨fun x hx => ?_, by simp⟩
        simp only [Finset.mem_singleton] at hx
        subst hx
        omega
    · intro x hx
      simp only [V, Finset.mem_singleton] at hx
      subst hx
      simp
  | succ m ih =>
    rcases ih with ⟨F, hF_card, hF_nps, hF_sub⟩
    choose G hG_card hG_nps hG_sub using fun (E : Finset ℕ) (hE : E ∈ F) => hstep m E (hF_nps E hE)
    let F' : Finset (Finset ℕ) := F.attach.biUnion (fun ⟨E, hE⟩ => G E hE)
    refine ⟨F', ?_, ?_, ?_⟩
    · calc F'.card ≤ ∑ x ∈ F.attach, (G x.1 x.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ F.attach, B h m := Finset.sum_le_sum fun x _ => hG_card x.1 x.2
        _ = F.attach.card * B h m := by simp [Finset.sum_const, smul_eq_mul]
        _ = F.card * B h m := by rw [Finset.card_attach]
        _ ≤ BProd B h m * B h m := Nat.mul_le_mul_right _ hF_card
        _ = BProd B h (m + 1) := rfl
    · intro E hE
      simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hE
      rcases hE with ⟨D, hD, hED⟩
      exact hG_nps D hD E hED
    · intro n' hn'
      simp only [V, PalStep, Finset.mem_filter, Finset.mem_range] at hn'
      rcases hn' with ⟨hn'_lt, n, hn_V, hnn', hzn, hzn', hpal⟩
      rcases Finset.mem_biUnion.mp (hF_sub hn_V) with ⟨D, hDF, hnD⟩
      have hn'_step : n' ∈ PalStep z' D :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn'_lt, n, hnD, hnn', hzn, hzn', hpal⟩
      rcases Finset.mem_biUnion.mp (hG_sub D hDF hn'_step) with ⟨E, hEG, hn'E⟩
      refine Finset.mem_biUnion.mpr ⟨E, ?_, hn'E⟩
      simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨D, hDF, hEG⟩

end OMA.S_arxiv_2201_09556.Proof

section Solution
open scoped Classical
open OMA.S_arxiv_2201_09556.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09556.main := by
  intro α _ u hpal
  by_contra hnper
  rcases bounded_factor_of_bounded_prefix hpal with ⟨K, hK⟩
  rcases nps_palStep_cover with ⟨B, hB_poly, hstep⟩
  have hsum_poly : ∀ n, ∃ A d, ∀ h, 1 ≤ h →
      (∑ m ∈ Finset.range n, BProd B h m * npsBound m) ≤ A * h ^ d := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, fun _ _ => by simp⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact poly_bound_add ih (poly_bound_mul (BProd_poly hB_poly n) (npsBound_poly n))
  rcases hsum_poly (K + 1) with ⟨M_K, D_K, hMK⟩
  rcases exists_poly_lt_two_pow M_K D_K with ⟨h₀, hh₀, hh₀_lt⟩
  rcases exists_ordinary_padded_factor hpal hnper h₀ hh₀ with
    ⟨_K', a', b', offset, h, z', z, _hK', hab', hz'_eq, hz'_odd, hz'_none,
      hoffset, hz'_len_eq, hoff_len, hz_eq, hz_lo, hz_count, hh₀_le_h, hz'_lo_bound⟩
  have hh_pos : 1 ≤ h := hh₀.trans hh₀_le_h
  let Ls := (lowOrderLengths z).sort (· ≤ ·)
  have hLs_len : Ls.length = h := by
    rw [← hz_count]; exact Finset.length_sort _
  let m := (h + 1) / 2
  have hm_pos : 1 ≤ m := by omega
  let len : ℕ → ℕ := fun i => if hi : 2 * i < Ls.length then Ls[2 * i] else 0
  have hlen_mem : ∀ i < m, len i ∈ lowOrderLengths z := by
    intro i hi
    have h2i : 2 * i < Ls.length := by rw [hLs_len]; omega
    simp only [len, dif_pos h2i]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h2i)
  have hlen_pos : ∀ i < m, 1 ≤ len i := by
    intro i hi
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hlen_mem i hi)).1).1
  have hlen_le : ∀ i < m, len i ≤ z.length := by
    intro i hi
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hlen_mem i hi)).1).2
  have hlen_lo : ∀ i < m, IsLowOrderPal (z.take (len i)) := by
    intro i hi
    exact (Finset.mem_filter.mp (hlen_mem i hi)).2
  have hlen_pal : ∀ i < m, IsPal (z.take (len i)) := fun i hi => (hlen_lo i hi).2.1
  have hlen0 : len 0 = 1 := by
    have h0_lt : 2 * 0 < Ls.length := by rw [hLs_len]; omega
    simp only [len, Nat.mul_zero, dif_pos h0_lt]
    have h1_mem_Ls : 1 ∈ Ls := (Finset.mem_sort (· ≤ ·)).mpr (one_mem_lowOrderLengths hz_lo.1)
    rcases List.mem_iff_getElem.mp h1_mem_Ls with ⟨idx, hidx, hidx_eq⟩
    have hle1 : 1 ≤ Ls[0]'h0_lt := by simpa [len, dif_pos h0_lt] using hlen_pos 0 hm_pos
    have hge1 : Ls[0]'h0_lt ≤ 1 := by
      by_cases hidx0 : idx = 0
      · subst hidx0; exact hidx_eq.le
      · have hlt : Ls[0]'(by omega) < Ls[idx]'hidx :=
          finset_sort_strictMono (lowOrderLengths z) 0 idx (by omega) hidx
        omega
    omega
  have hlen_double : ∀ i, i + 1 < m → 2 * len i < len (i + 1) := by
    intro i hi
    have h0 : 2 * i < Ls.length := by rw [hLs_len]; omega
    have h1 : 2 * i + 1 < Ls.length := by rw [hLs_len]; omega
    have h2 : 2 * (i + 1) < Ls.length := by rw [hLs_len]; omega
    simp only [len, dif_pos h0, dif_pos h2]
    have hm1 : Ls[2 * i + 1] ∈ lowOrderLengths z :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
    have hlo1 := hlen_lo i (by omega)
    have hlo2 : IsLowOrderPal (z.take Ls[2 * i + 1]) := (Finset.mem_filter.mp hm1).2
    have hlo3 := hlen_lo (i + 1) hi
    simp only [len, dif_pos h0, dif_pos h2] at hlo1 hlo3
    have hlt1 : Ls[2 * i] < Ls[2 * i + 1] :=
      finset_sort_strictMono (lowOrderLengths z) (2 * i) (2 * i + 1) (by omega) h1
    have hlt2 : Ls[2 * i + 1] < Ls[2 * (i + 1)] :=
      finset_sort_strictMono (lowOrderLengths z) (2 * i + 1) (2 * (i + 1)) (by omega) h2
    have hle12 : Ls[2 * i] ≤ Ls[2 * i + 1] := hlt1.le
    have hle23 : Ls[2 * i + 1] ≤ Ls[2 * (i + 1)] := hlt2.le
    have hle_z1 : Ls[2 * i] ≤ z.length := by simpa [len, dif_pos h0] using hlen_le i (by omega)
    have hle_z2 : Ls[2 * i + 1] ≤ z.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
    have hle_z3 : Ls[2 * (i + 1)] ≤ z.length := by simpa [len, dif_pos h2] using hlen_le (i + 1) hi
    have hpref12 : z.take Ls[2 * i] <+: z.take Ls[2 * i + 1] := by
      have htake : z.take Ls[2 * i] = (z.take Ls[2 * i + 1]).take Ls[2 * i] := by
        rw [List.take_take, Nat.min_eq_left hle12]
      rw [htake]
      exact List.take_prefix _ _
    have hpref23 : z.take Ls[2 * i + 1] <+: z.take Ls[2 * (i + 1)] := by
      have htake : z.take Ls[2 * i + 1] = (z.take Ls[2 * (i + 1)]).take Ls[2 * i + 1] := by
        rw [List.take_take, Nat.min_eq_left hle23]
      rw [htake]
      exact List.take_prefix _ _
    have hlen_t1 : (z.take Ls[2 * i]).length = Ls[2 * i] := by
      rw [List.length_take]; exact Nat.min_eq_left hle_z1
    have hlen_t2 : (z.take Ls[2 * i + 1]).length = Ls[2 * i + 1] := by
      rw [List.length_take]; exact Nat.min_eq_left hle_z2
    have hlen_t3 : (z.take Ls[2 * (i + 1)]).length = Ls[2 * (i + 1)] := by
      rw [List.length_take]; exact Nat.min_eq_left hle_z3
    have hd := lowOrder_double_step hlo1 hlo2 hlo3 hpref12 hpref23
      (by rw [hlen_t1, hlen_t2]; exact hlt1)
      (by rw [hlen_t2, hlen_t3]; exact hlt2)
    rwa [hlen_t1, hlen_t3] at hd
  let CB : Finset ℕ := ((treeLevel len m (m - 1)).map Prod.fst).toFinset
  have hCB_card : CB.card = 2 ^ ((h + 1) / 2 - 1) := by
    rw [List.toFinset_card_of_nodup (treeLevel_fst_inj len m hlen_pos hlen_double (m - 1) (by omega))]
    simp [treeLevel_length, m]
  have hCB_lt_z : ∀ x ∈ CB, x < z.length := by
    intro x hx
    dsimp only [CB] at hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hprops := treeLevel_props z len m hm_pos hlen_le hlen_pal hlen_double (m - 1) (by omega) p hp
    have hm_sub : m - 1 - (m - 1) = 0 := by omega
    rw [hm_sub, hlen0] at hprops
    omega
  have hCB_even : ∀ x ∈ CB, Even x := by
    intro x hx
    dsimp only [CB] at hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hprops := treeLevel_props z len m hm_pos hlen_le hlen_pal hlen_double (m - 1) (by omega) p hp
    have hm_sub : m - 1 - (m - 1) = 0 := by omega
    rw [hm_sub, hlen0] at hprops
    have hz_pos : 0 < z.length := List.length_pos_of_ne_nil hz_lo.1
    have hxp_lt : p.1 < z.length := by omega
    have hget0 : z[p.1]'hxp_lt = z[0]'hz_pos := by
      have hlen1 : (listSlice z p.1 p.2).length = 1 := by
        rw [listSlice_length _ (by omega) hprops.2.1]; omega
      have hlen2 : (z.take 1).length = 1 := by rw [List.length_take]; omega
      have h1 : (listSlice z p.1 p.2)[0]'(by rw [hlen1]; omega) = z[p.1]'hxp_lt :=
        listSlice_getElem z (by rw [hlen1]; omega) (by omega)
      have h2 : (z.take 1)[0]'(by rw [hlen2]; omega) = z[0]'hz_pos := List.getElem_take
      have h3 : (listSlice z p.1 p.2)[0]'(by rw [hlen1]; omega) =
          (z.take 1)[0]'(by rw [hlen2]; omega) := by simp only [hprops.2.2]
      exact h1.symm.trans (h3.trans h2)
    have hget_z : ∀ i (hi : i < z.length), z[i]'hi = z'[offset + i]'(by omega) := by
      intro i hi
      have hlen_sl : (listSlice z' offset (offset + z.length)).length = z.length := by
        rw [@listSlice_length _ z' offset (offset + z.length) (by omega) hoff_len]
        omega
      have hi_sl : i < (listSlice z' offset (offset + z.length)).length := by omega
      have h1 : some (z[i]'hi) = some ((listSlice z' offset (offset + z.length))[i]'hi_sl) := by
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
        conv_lhs => rw [hz_eq]
      exact (Option.some.inj h1).trans (@listSlice_getElem _ z' offset (offset + z.length) i hi_sl (by omega))
    rw [hget_z p.1 hxp_lt, hget_z 0 hz_pos] at hget0
    rcases hoffset with rfl | rfl
    · have hnone0 : z'[0 + 0]'(by omega) = none := (hz'_none 0 (by omega)).mpr ⟨0, rfl⟩
      rw [hnone0] at hget0
      have hev := (hz'_none (0 + p.1) (by omega)).mp hget0
      simpa using hev
    · have hodd1 : z'[1 + 0]'(by omega) ≠ none := by
        intro h
        rcases (hz'_none 1 (by omega)).mp h with ⟨r, hr⟩
        omega
      have hodd_p : z'[1 + p.1]'(by omega) ≠ none := by rw [hget0]; exact hodd1
      have hnot_even : ¬ Even (1 + p.1) := fun h => hodd_p ((hz'_none (1 + p.1) (by omega)).mpr h)
      exact Nat.not_odd_iff_even.mp (fun h => hnot_even (Odd.add_odd ⟨0, rfl⟩ h))
  have hsparse : ∀ n₁ n₂ ξ : ℕ, n₁ ≤ n₂ → n₂ < z'.length → 0 < ξ →
      HasPeriod (listSlice z' n₁ (n₂ + 1)) ξ →
      ∃ A : Finset ℕ, A.card ≤ 13 ∧
        CB.filter (fun x => n₁ ≤ x ∧ x ≤ n₂) ⊆ A.biUnion (fun a => Finset.Ico a (a + ξ)) := by
    intro n₁ n₂ ξ hn₁₂ hn₂ hξ hper
    rcases hoffset with rfl | rfl
    · have hz_eq' : z = z' := by
        rw [hz_eq, Nat.zero_add]
        have hlen_eq : z.length = z'.length := by omega
        rw [hlen_eq]
        exact listSlice_full z'
      have hper_z : HasPeriod (listSlice z n₁ (n₂ + 1)) ξ := by rwa [hz_eq']
      have hn₂_z : n₂ < z.length := by rwa [hz_eq']
      rcases z_binary_tree_sparse z len m hm_pos hlen0 hlen_pos hlen_le hlen_pal hlen_lo hlen_double
        n₁ n₂ ξ hn₁₂ hn₂_z hξ hper_z with ⟨A, hA_card, hA_cov⟩
      exact ⟨A, hA_card.trans (by omega), hA_cov⟩
    · by_cases hlt : n₁ = n₂
      · refine ⟨{n₂}, by simp, fun x hx => ?_⟩
        simp only [Finset.mem_filter] at hx
        have hxn2 : x = n₂ := by omega
        subst hxn2
        simp [hξ]
      · have hn₁_lt_n₂ : n₁ < n₂ := Nat.lt_of_le_of_ne hn₁₂ hlt
        let b₀ := min (n₂ - 1) (z.length - 1)
        by_cases ha₀b₀ : n₁ ≤ b₀
        · have hb₀_lt_z : b₀ < z.length := by
            have hz_pos : 0 < z.length := List.length_pos_of_ne_nil hz_lo.1
            omega
          have hslice_z : listSlice z n₁ (b₀ + 1) =
              listSlice (listSlice z' n₁ (n₂ + 1)) 1 (b₀ + 2 - n₁) := by
            rw [hz_eq, listSlice_listSlice _ (by omega) (by omega),
              listSlice_listSlice _ (by omega) (by omega)]
            congr 1 <;> omega
          have hper_z : HasPeriod (listSlice z n₁ (b₀ + 1)) ξ := by
            rw [hslice_z]; exact hasPeriod_listSlice hper
          rcases z_binary_tree_sparse z len m hm_pos hlen0 hlen_pos hlen_le hlen_pal hlen_lo hlen_double
            n₁ b₀ ξ ha₀b₀ hb₀_lt_z hξ hper_z with ⟨A, hA_card, hA_cov⟩
          refine ⟨insert n₂ A, (Finset.card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
          simp only [Finset.mem_filter] at hx
          by_cases hxn2 : x = n₂
          · rw [hxn2]
            exact Finset.mem_biUnion.mpr ⟨n₂, Finset.mem_insert_self _ _, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
          · have hxz : x < z.length := hCB_lt_z x hx.1
            have hx_in : x ∈ CB.filter (fun y => n₁ ≤ y ∧ y ≤ b₀) :=
              Finset.mem_filter.mpr ⟨hx.1, hx.2.1, by omega⟩
            rcases Finset.mem_biUnion.mp (hA_cov hx_in) with ⟨a, haA, hxa⟩
            exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_of_mem haA, hxa⟩
        · refine ⟨{n₂}, by simp, fun x hx => ?_⟩
          simp only [Finset.mem_filter] at hx
          have hxz : x < z.length := hCB_lt_z x hx.1
          have hxn2 : x = n₂ := by omega
          rw [hxn2]
          simp [hξ]
  have hCB_in_V : CB ⊆ (Finset.range (K + 1)).biUnion (V z') := by
    intro x hx
    rcases hCB_even x hx with ⟨r, hr⟩
    have hx_lt_z' : x < z'.length := by have := hCB_lt_z x hx; omega
    have h2r_lt : 2 * r < z'.length := by omega
    have hV := palFactorization_to_V hab' hK
    dsimp only at hV
    rw [← hz'_eq] at hV
    rcases hV r h2r_lt with ⟨j, hjK, hjV⟩
    have hx_eq : x = 2 * r := by omega
    rw [hx_eq]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hjV⟩
  have hV_cov := V_nps_cover z' h hh_pos hz'_none hz'_odd hz'_lo_bound B
    (hstep α z' h hh_pos hz'_none hz'_odd hz'_lo_bound)
  have hCB_bound : CB.card ≤ ∑ j ∈ Finset.range (K + 1), BProd B h j * npsBound j := by
    have hsub : CB ⊆ (Finset.range (K + 1)).biUnion (fun j => V z' j ∩ CB) := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hCB_in_V hx) with ⟨j, hj, hxj⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hxj, hx⟩⟩
    calc CB.card
        ≤ ((Finset.range (K + 1)).biUnion (fun j => V z' j ∩ CB)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (K + 1), (V z' j ∩ CB).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (K + 1), BProd B h j * npsBound j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases hV_cov j with ⟨F, hF_card, hF_nps, hF_sub⟩
          have hsub_j : V z' j ∩ CB ⊆ F.biUnion (fun E => E ∩ CB) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxV, hxCB⟩
            rcases Finset.mem_biUnion.mp (hF_sub hxV) with ⟨E, hEF, hxE⟩
            exact Finset.mem_biUnion.mpr ⟨E, hEF, Finset.mem_inter.mpr ⟨hxE, hxCB⟩⟩
          calc (V z' j ∩ CB).card
              ≤ (F.biUnion (fun E => E ∩ CB)).card := Finset.card_le_card hsub_j
            _ ≤ ∑ E ∈ F, (E ∩ CB).card := Finset.card_biUnion_le
            _ ≤ ∑ _E ∈ F, npsBound j :=
                Finset.sum_le_sum fun E hE => nps_cb_bound z' CB hsparse j E (hF_nps E hE)
            _ = F.card * npsBound j := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ BProd B h j * npsBound j := Nat.mul_le_mul_right _ hF_card
  have hcontra : CB.card < CB.card := by
    calc CB.card ≤ ∑ j ∈ Finset.range (K + 1), BProd B h j * npsBound j := hCB_bound
      _ ≤ M_K * h ^ D_K := hMK h hh_pos
      _ < 2 ^ ((h + 1) / 2 - 1) := hh₀_lt h hh₀_le_h
      _ = CB.card := hCB_card.symm
  exact Nat.lt_irrefl _ hcontra

end Solution

