import OMAStatements.S_oeis_a301426

/-!
Part 1 (test file): the potential on finite sets of rooms and the one-night inequalities.
-/

namespace PrincessProof

open Finset

/-- Rooms adjacent to a room of `S`, inside the castle `1..n`. -/
def nbr (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.image (fun r => r + 1) ∪ S.image (fun r => r - 1)).filter (fun q => 1 ≤ q ∧ q ≤ n)

lemma mem_nbr {n : ℕ} {S : Finset ℕ} {q : ℕ} (hS : ∀ r ∈ S, 1 ≤ r) :
    q ∈ nbr n S ↔ 1 ≤ q ∧ q ≤ n ∧ (q + 1 ∈ S ∨ ∃ r ∈ S, r + 1 = q) := by
  unfold nbr
  simp only [mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
    · left
      have := hS r hr
      have e : r - 1 + 1 = r := by omega
      rw [e]
      exact hr
  · rintro ⟨h1, h2, h | ⟨r, hr, rfl⟩⟩
    · exact ⟨Or.inr ⟨q + 1, h, by omega⟩, h1, h2⟩
    · exact ⟨Or.inl ⟨r, hr, rfl⟩, h1, h2⟩

/-- Weight of a room: the two end rooms count 1, the others 2. -/
def wt (n r : ℕ) : ℕ := if r = 1 ∨ r = n then 1 else 2

/-- The potential of a set of rooms. -/
def Q (n : ℕ) (S : Finset ℕ) : ℕ := ∑ r ∈ S, wt n r

lemma wt_le_two (n r : ℕ) : wt n r ≤ 2 := by
  unfold wt
  split_ifs <;> omega

lemma Q_empty (n : ℕ) : Q n ∅ = 0 := by simp [Q]

/-- Removing the searched rooms lowers the potential by at most 2 per removed room. -/
lemma Q_sdiff (n : ℕ) (S K : Finset ℕ) : Q n S ≤ Q n (S \ K) + 2 * (S ∩ K).card := by
  unfold Q
  have h : ∑ r ∈ S, wt n r = ∑ r ∈ S \ K, wt n r + ∑ r ∈ S ∩ K, wt n r := by
    rw [← Finset.sum_union]
    · congr 1
      ext r
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [mem_sdiff, mem_inter] at h1 h2
      exact h1.2 h2.2
  rw [h]
  have h2 : ∑ r ∈ S ∩ K, wt n r ≤ ∑ _r ∈ S ∩ K, 2 := Finset.sum_le_sum (fun r _ => wt_le_two n r)
  simp only [Finset.sum_const, smul_eq_mul] at h2
  omega


/-- Indicator of a proposition as a natural number. -/
def ind (c : Prop) [Decidable c] : ℕ := if c then 1 else 0

lemma ind_le (c : Prop) [Decidable c] : ind c ≤ 1 := by
  unfold ind; split_ifs <;> omega

lemma ind_pos {c : Prop} [Decidable c] (h : c) : ind c = 1 := by
  unfold ind; rw [if_pos h]

lemma ind_neg {c : Prop} [Decidable c] (h : ¬ c) : ind c = 0 := by
  unfold ind; rw [if_neg h]

lemma ind_mono {c d : Prop} [Decidable c] [Decidable d] (h : c → d) : ind c ≤ ind d := by
  by_cases hc : c
  · rw [ind_pos hc, ind_pos (h hc)]
  · rw [ind_neg hc]; omega

lemma ind_excl {c d : Prop} [Decidable c] [Decidable d] (h : ¬ (c ∧ d)) : ind c + ind d ≤ 1 := by
  by_cases hc : c
  · have hd : ¬ d := fun hd => h ⟨hc, hd⟩
    rw [ind_pos hc, ind_neg hd]
  · rw [ind_neg hc]
    have := ind_le d
    omega

lemma Q_card {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ) :
    Q n S + ind (1 ∈ S) + ind (n ∈ S) = 2 * S.card := by
  unfold Q ind
  have h1 : ∑ r ∈ S, (if r = 1 then 1 else 0) = (if 1 ∈ S then 1 else 0) :=
    Finset.sum_ite_eq' S 1 (fun _ => 1)
  have h2 : ∑ r ∈ S, (if r = n then 1 else 0) = (if n ∈ S then 1 else 0) :=
    Finset.sum_ite_eq' S n (fun _ => 1)
  rw [← h1, ← h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h3 : ∀ r ∈ S, wt n r + (if r = 1 then 1 else 0) + (if r = n then 1 else 0) = 2 := by
    intro r _
    unfold wt
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h3]
  simp [mul_comm]

lemma card_filter_lt {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (S.filter (fun r => r < n)).card + ind (n ∈ S) = S.card := by
  have e : S.filter (fun r => r < n) = S.erase n := by
    ext r
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      have := (mem_Icc.mp (hS h2)).2
      exact ⟨h2, by omega⟩
  rw [e]
  by_cases h : n ∈ S
  · rw [card_erase_of_mem h, ind_pos h]
    have : 0 < S.card := card_pos.mpr ⟨n, h⟩
    omega
  · rw [erase_eq_of_notMem h, ind_neg h]
    omega

lemma card_nbr_ge {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (S.filter (fun r => r < n)).card + (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card
      ≤ (nbr n S).card := by
  have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr => (mem_Icc.mp (hS hr)).1
  have hSn : ∀ r ∈ S, r ≤ n := fun r hr => (mem_Icc.mp (hS hr)).2
  have cU : ((S.filter (fun r => r < n)).image (fun r => r + 1)).card
      = (S.filter (fun r => r < n)).card := by
    apply card_image_of_injective
    intro a b h
    simp only at h
    omega
  have cD : ((S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).image (fun r => r - 1)).card
      = (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card := by
    apply card_image_of_injOn
    intro a ha b hb h
    rw [Finset.mem_coe, mem_filter] at ha hb
    simp only at h
    omega
  have hdisj : Disjoint ((S.filter (fun r => r < n)).image (fun r => r + 1))
      ((S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).image (fun r => r - 1)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mem_image, mem_filter] at hq1 hq2
    obtain ⟨s, ⟨hs, hsn⟩, rfl⟩ := hq1
    obtain ⟨r, ⟨hr, hr2, hr3⟩, hrq⟩ := hq2
    apply hr3
    have e : r - 2 = s := by omega
    rw [e]
    exact hs
  have hsub : (S.filter (fun r => r < n)).image (fun r => r + 1) ∪
      (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).image (fun r => r - 1) ⊆ nbr n S := by
    intro q hq
    rw [mem_nbr hS1]
    simp only [mem_union, mem_image, mem_filter] at hq
    rcases hq with ⟨s, ⟨hs, hsn⟩, rfl⟩ | ⟨r, ⟨hr, hr2, hr3⟩, rfl⟩
    · exact ⟨by omega, by omega, Or.inr ⟨s, hs, rfl⟩⟩
    · have := hSn r hr
      refine ⟨by omega, by omega, Or.inl ?_⟩
      have e : r - 1 + 1 = r := by omega
      rw [e]
      exact hr
  calc (S.filter (fun r => r < n)).card + (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card
      = ((S.filter (fun r => r < n)).image (fun r => r + 1) ∪
          (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).image (fun r => r - 1)).card := by
        rw [card_union_of_disjoint hdisj, cU, cD]
    _ ≤ (nbr n S).card := card_le_card hsub

lemma Q_nbr_core {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    Q n S + 2 * (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card + ind (1 ∈ S)
      ≤ Q n (nbr n S) + ind (n ∈ S) + ind (n - 1 ∈ S) + ind (2 ∈ S) := by
  have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr => (mem_Icc.mp (hS hr)).1
  have hSn : ∀ r ∈ S, r ≤ n := fun r hr => (mem_Icc.mp (hS hr)).2
  have hQS := Q_card hn S
  have hQN := Q_card hn (nbr n S)
  have hc := card_nbr_ge hS
  have hf := card_filter_lt hS
  have j1 : ind (1 ∈ nbr n S) ≤ ind (2 ∈ S) := by
    apply ind_mono
    intro h
    rw [mem_nbr hS1] at h
    rcases h with ⟨_, _, h | ⟨r, hr, hr1⟩⟩
    · exact h
    · have := hS1 r hr
      omega
  have jn : ind (n ∈ nbr n S) ≤ ind (n - 1 ∈ S) := by
    apply ind_mono
    intro h
    rw [mem_nbr hS1] at h
    rcases h with ⟨_, _, h | ⟨r, hr, hr1⟩⟩
    · have := hSn _ h
      omega
    · have e : n - 1 = r := by omega
      rw [e]
      exact hr
  omega


lemma nbr_subset (n : ℕ) (S : Finset ℕ) : nbr n S ⊆ Icc 1 n := by
  intro q hq
  unfold nbr at hq
  rw [mem_filter] at hq
  exact mem_Icc.mpr hq.2

lemma nbr_empty (n : ℕ) : nbr n ∅ = ∅ := by
  simp [nbr]

lemma nbr_nonempty {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Icc 1 n) (hne : S.Nonempty) :
    (nbr n S).Nonempty := by
  have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr => (mem_Icc.mp (hS hr)).1
  obtain ⟨r, hr⟩ := hne
  have h1 := (mem_Icc.mp (hS hr)).1
  have h2 := (mem_Icc.mp (hS hr)).2
  by_cases h : r < n
  · exact ⟨r + 1, (mem_nbr hS1).mpr ⟨by omega, by omega, Or.inr ⟨r, hr, rfl⟩⟩⟩
  · refine ⟨r - 1, (mem_nbr hS1).mpr ⟨by omega, by omega, Or.inl ?_⟩⟩
    have e : r - 1 + 1 = r := by omega
    rw [e]
    exact hr

/-- One night without searching never lowers the potential of a set of rooms of one parity. -/
lemma Q_nbr_ge {n p : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Icc 1 n)
    (hpar : ∀ r ∈ S, r % 2 = p) : Q n S ≤ Q n (nbr n S) := by
  have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr => (mem_Icc.mp (hS hr)).1
  have core := Q_nbr_core hn hS
  have e12 : ind (1 ∈ S) + ind (2 ∈ S) ≤ 1 := by
    apply ind_excl
    rintro ⟨h1, h2⟩
    have := hpar 1 h1
    have := hpar 2 h2
    omega
  have enn : ind (n ∈ S) + ind (n - 1 ∈ S) ≤ 1 := by
    apply ind_excl
    rintro ⟨h1, h2⟩
    have := hpar n h1
    have := hpar (n - 1) h2
    omega
  by_cases hne : S.Nonempty
  · have haS : S.min' hne ∈ S := S.min'_mem hne
    have hmin : ∀ r ∈ S, S.min' hne ≤ r := fun r hr => S.min'_le r hr
    by_cases ha2 : 2 ≤ S.min' hne
    · have haL : S.min' hne ∈ S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S) := by
        rw [mem_filter]
        refine ⟨haS, ha2, ?_⟩
        intro h
        have := hmin _ h
        omega
      have hL : 1 ≤ (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card := card_pos.mpr ⟨_, haL⟩
      have := ind_le (2 ∈ S)
      omega
    · have ha1 : S.min' hne = 1 := by
        have := hS1 _ haS
        omega
      have h1 : ind (1 ∈ S) = 1 := by
        apply ind_pos
        rw [← ha1]
        exact haS
      omega
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [nbr_empty]

/-- If the set is not empty and misses a room of its own parity, the potential grows. -/
lemma Q_nbr_gt {n p : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Icc 1 n)
    (hpar : ∀ r ∈ S, r % 2 = p) (hne : S.Nonempty)
    {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (hvp : v % 2 = p) (hvS : v ∉ S) :
    Q n S + 1 ≤ Q n (nbr n S) := by
  have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr => (mem_Icc.mp (hS hr)).1
  have core := Q_nbr_core hn hS
  have e12 : ind (1 ∈ S) + ind (2 ∈ S) ≤ 1 := by
    apply ind_excl
    rintro ⟨h1, h2⟩
    have := hpar 1 h1
    have := hpar 2 h2
    omega
  have enn : ind (n ∈ S) + ind (n - 1 ∈ S) ≤ 1 := by
    apply ind_excl
    rintro ⟨h1, h2⟩
    have := hpar n h1
    have := hpar (n - 1) h2
    omega
  by_cases hex : ∃ s ∈ S, v < s
  · obtain ⟨s0, hs0, hs0v⟩ := hex
    have hT : (S.filter (fun s => v < s)).Nonempty := ⟨s0, by rw [mem_filter]; exact ⟨hs0, hs0v⟩⟩
    have hrT := Finset.min'_mem _ hT
    rw [mem_filter] at hrT
    obtain ⟨hrS, hvr⟩ := hrT
    have hrmin : ∀ s ∈ S, v < s → (S.filter (fun s => v < s)).min' hT ≤ s :=
      fun s hs hvs => Finset.min'_le _ s (by rw [mem_filter]; exact ⟨hs, hvs⟩)
    have hrp := hpar _ hrS
    have hrL : (S.filter (fun s => v < s)).min' hT ∈ S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S) := by
      rw [mem_filter]
      refine ⟨hrS, by omega, ?_⟩
      intro h
      by_cases hc : v < (S.filter (fun s => v < s)).min' hT - 2
      · have := hrmin _ h hc
        omega
      · have e : (S.filter (fun s => v < s)).min' hT - 2 = v := by omega
        rw [e] at h
        exact hvS h
    by_cases h2 : 2 ∈ S
    · have h2L : 2 ∈ S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S) := by
        rw [mem_filter]
        refine ⟨h2, le_refl 2, ?_⟩
        intro h
        have := hS1 _ h
        omega
      have hL : 2 ≤ (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card := by
        have hsub : ({2, (S.filter (fun s => v < s)).min' hT} : Finset ℕ)
            ⊆ S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S) := by
          intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h2L
          · exact hrL
        have hc : ({2, (S.filter (fun s => v < s)).min' hT} : Finset ℕ).card = 2 :=
          Finset.card_pair (by omega)
        have := card_le_card hsub
        omega
      have := ind_le (2 ∈ S)
      omega
    · have hL : 1 ≤ (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card := card_pos.mpr ⟨_, hrL⟩
      have i2 : ind (2 ∈ S) = 0 := ind_neg h2
      omega
  · have hle : ∀ s ∈ S, s ≤ v := by
      intro s hs
      by_contra hc
      exact hex ⟨s, hs, by omega⟩
    have hnS : n ∉ S := by
      intro h
      have h1 := hle n h
      have e : n = v := by omega
      rw [e] at h
      exact hvS h
    have hn1S : n - 1 ∉ S := by
      intro h
      have h1 := hle _ h
      have h2 := hpar _ h
      have hv' : v ≠ n - 1 := by
        intro e
        rw [e] at hvS
        exact hvS h
      omega
    have in0 : ind (n ∈ S) = 0 := ind_neg hnS
    have in10 : ind (n - 1 ∈ S) = 0 := ind_neg hn1S
    have haS : S.min' hne ∈ S := S.min'_mem hne
    have hmin : ∀ r ∈ S, S.min' hne ≤ r := fun r hr => S.min'_le r hr
    by_cases ha2 : 2 ≤ S.min' hne
    · have haL : S.min' hne ∈ S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S) := by
        rw [mem_filter]
        refine ⟨haS, ha2, ?_⟩
        intro h
        have := hmin _ h
        omega
      have hL : 1 ≤ (S.filter (fun r => 2 ≤ r ∧ r - 2 ∉ S)).card := card_pos.mpr ⟨_, haL⟩
      have := ind_le (2 ∈ S)
      omega
    · have ha1 : S.min' hne = 1 := by
        have := hS1 _ haS
        omega
      have h1 : ind (1 ∈ S) = 1 := by
        apply ind_pos
        rw [← ha1]
        exact haS
      omega


/-- Rooms where the princess can still be on night `t`, if she started in `Z0` and has not been
found on the nights before `t`. -/
def evo (n : ℕ) (plan : ℕ → Finset ℕ) (Z0 : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Z0
  | t + 1 => nbr n (evo n plan Z0 t \ plan t)

lemma evo_succ (n : ℕ) (plan : ℕ → Finset ℕ) (Z0 : Finset ℕ) (t : ℕ) :
    evo n plan Z0 (t + 1) = nbr n (evo n plan Z0 t \ plan t) := rfl

lemma evo_subset {n : ℕ} (plan : ℕ → Finset ℕ) {Z0 : Finset ℕ} (hZ : Z0 ⊆ Icc 1 n) :
    ∀ t, evo n plan Z0 t ⊆ Icc 1 n
  | 0 => hZ
  | _ + 1 => nbr_subset _ _

lemma evo_parity {n p : ℕ} (plan : ℕ → Finset ℕ) {Z0 : Finset ℕ} (hZ : Z0 ⊆ Icc 1 n)
    (hp : ∀ r ∈ Z0, r % 2 = p) : ∀ t, ∀ r ∈ evo n plan Z0 t, (r + t) % 2 = p := by
  intro t
  induction t with
  | zero =>
    intro r hr
    exact hp r hr
  | succ t ih =>
    intro r hr
    have hS1 : ∀ x ∈ evo n plan Z0 t \ plan t, 1 ≤ x := by
      intro x hx
      exact (mem_Icc.mp (evo_subset plan hZ t (mem_sdiff.mp hx).1)).1
    rw [evo_succ, mem_nbr hS1] at hr
    rcases hr with ⟨_, _, h | ⟨r', hr', rfl⟩⟩
    · have := ih _ (mem_sdiff.mp h).1
      omega
    · have := ih _ (mem_sdiff.mp hr').1
      omega

/-- Every room of `evo t` is the end of an itinerary that avoids all searches before night `t`. -/
lemma evo_walk {n : ℕ} (plan : ℕ → Finset ℕ) {Z0 : Finset ℕ} (hZ : Z0 ⊆ Icc 1 n) :
    ∀ t r, r ∈ evo n plan Z0 t →
      ∃ p : ℕ → ℕ, p t = r ∧ (∀ s, s ≤ t → 1 ≤ p s ∧ p s ≤ n) ∧
        (∀ s, s < t → (p (s + 1) = p s + 1 ∨ p (s + 1) + 1 = p s)) ∧
        (∀ s, s < t → p s ∉ plan s) := by
  intro t
  induction t with
  | zero =>
    intro r hr
    refine ⟨fun _ => r, rfl, ?_, ?_, ?_⟩
    · intro s _
      exact mem_Icc.mp (hZ hr)
    · intro s hs
      omega
    · intro s hs
      omega
  | succ t ih =>
    intro r hr
    have hS1 : ∀ x ∈ evo n plan Z0 t \ plan t, 1 ≤ x := by
      intro x hx
      exact (mem_Icc.mp (evo_subset plan hZ t (mem_sdiff.mp hx).1)).1
    rw [evo_succ, mem_nbr hS1] at hr
    obtain ⟨hr1, hrn, h⟩ := hr
    have hex : ∃ r', r' ∈ evo n plan Z0 t ∧ r' ∉ plan t ∧ (r = r' + 1 ∨ r + 1 = r') := by
      rcases h with h | ⟨r', hr', rfl⟩
      · rw [mem_sdiff] at h
        exact ⟨r + 1, h.1, h.2, Or.inr rfl⟩
      · rw [mem_sdiff] at hr'
        exact ⟨r', hr'.1, hr'.2, Or.inl rfl⟩
    obtain ⟨r', hr'Z, hr'K, hadj⟩ := hex
    obtain ⟨p, hpt, hrange, hadjp, havoid⟩ := ih r' hr'Z
    refine ⟨Function.update p (t + 1) r, by simp, ?_, ?_, ?_⟩
    · intro s hs
      by_cases e : s = t + 1
      · subst e
        rw [Function.update_self]
        exact ⟨hr1, hrn⟩
      · rw [Function.update_of_ne e]
        exact hrange s (by omega)
    · intro s hs
      by_cases e : s = t
      · subst e
        rw [Function.update_self, Function.update_of_ne (by omega), hpt]
        exact hadj
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hadjp s (by omega)
    · intro s hs
      rw [Function.update_of_ne (by omega)]
      by_cases e : s = t
      · subst e
        rw [hpt]
        exact hr'K
      · exact havoid s (by omega)

/-- Per-night cost of `k` rooms found contaminated: `2k - 1`, or `0` if `k = 0`. -/
def u (k : ℕ) : ℕ := if k = 0 then 0 else 2 * k - 1

lemma track_inv {n p : ℕ} (hn : 2 ≤ n) (plan : ℕ → Finset ℕ) {Z0 : Finset ℕ}
    (hZ : Z0 ⊆ Icc 1 n) (hp : ∀ r ∈ Z0, r % 2 = p) (hp2 : p < 2) (hQ0 : n ≤ Q n Z0 + 1) :
    ∀ t, n ≤ Q n (evo n plan Z0 t) + (∑ s ∈ range t, u ((evo n plan Z0 s ∩ plan s).card))
        + ind (evo n plan Z0 t = ∅) + 1 := by
  intro t
  have hp2' : p < 2 := hp2
  induction t with
  | zero =>
    have h0 : evo n plan Z0 0 = Z0 := rfl
    rw [h0, Finset.range_zero, Finset.sum_empty]
    omega
  | succ t ih =>
    have hZsub : evo n plan Z0 t ⊆ Icc 1 n := evo_subset plan hZ t
    have hZpar : ∀ r ∈ evo n plan Z0 t, r % 2 = (p + t) % 2 := by
      intro r hr
      have := evo_parity plan hZ hp t r hr
      omega
    have hS'sub : evo n plan Z0 t \ plan t ⊆ Icc 1 n := fun x hx => hZsub (mem_sdiff.mp hx).1
    have hS'par : ∀ r ∈ evo n plan Z0 t \ plan t, r % 2 = (p + t) % 2 :=
      fun r hr => hZpar r (mem_sdiff.mp hr).1
    have hsd := Q_sdiff n (evo n plan Z0 t) (plan t)
    rw [evo_succ, Finset.sum_range_succ]
    by_cases hx : (evo n plan Z0 t ∩ plan t).card = 0
    · have hdisj : evo n plan Z0 t ∩ plan t = ∅ := card_eq_zero.mp hx
      have hS' : evo n plan Z0 t \ plan t = evo n plan Z0 t := by
        ext x
        rw [mem_sdiff]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, fun hk => ?_⟩
          have : x ∈ evo n plan Z0 t ∩ plan t := mem_inter.mpr ⟨h, hk⟩
          rw [hdisj] at this
          exact absurd this (notMem_empty x)
      rw [hS', hx]
      have hge := Q_nbr_ge hn hZsub hZpar
      have hind : ind (nbr n (evo n plan Z0 t) = ∅) = ind (evo n plan Z0 t = ∅) := by
        by_cases hZe : evo n plan Z0 t = ∅
        · rw [ind_pos hZe, ind_pos (by rw [hZe, nbr_empty])]
        · have hne : (evo n plan Z0 t).Nonempty := nonempty_iff_ne_empty.mpr hZe
          have hne' := nbr_nonempty hn hZsub hne
          rw [ind_neg hZe, ind_neg (nonempty_iff_ne_empty.mp hne')]
      have hu0 : u 0 = 0 := rfl
      omega
    · have hpos : 0 < (evo n plan Z0 t ∩ plan t).card := by omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      rw [mem_inter] at hv
      have hZne : evo n plan Z0 t ≠ ∅ := ne_empty_of_mem hv.1
      have hiZ : ind (evo n plan Z0 t = ∅) = 0 := ind_neg hZne
      have hux : u ((evo n plan Z0 t ∩ plan t).card)
          = 2 * (evo n plan Z0 t ∩ plan t).card - 1 := by
        unfold u
        rw [if_neg hx]
      by_cases hS' : (evo n plan Z0 t \ plan t).Nonempty
      · have hvS : v ∉ evo n plan Z0 t \ plan t := by
          rw [mem_sdiff]
          exact fun h => h.2 hv.2
        have hv1 := (mem_Icc.mp (hZsub hv.1)).1
        have hvn := (mem_Icc.mp (hZsub hv.1)).2
        have hgt := Q_nbr_gt hn hS'sub hS'par hS' hv1 hvn (hZpar v hv.1) hvS
        omega
      · rw [not_nonempty_iff_eq_empty] at hS'
        rw [hS', Q_empty] at hsd
        rw [hS', nbr_empty, Q_empty, ind_pos rfl]
        omega

lemma track_bound {n p : ℕ} (hn : 2 ≤ n) (plan : ℕ → Finset ℕ) {Z0 : Finset ℕ}
    (hZ : Z0 ⊆ Icc 1 n) (hp : ∀ r ∈ Z0, r % 2 = p) (hp2 : p < 2) (hQ0 : n ≤ Q n Z0 + 1)
    (T : ℕ) (hT : evo n plan Z0 T = ∅) :
    n ≤ (∑ s ∈ range T, u ((evo n plan Z0 s ∩ plan s).card)) + 2 := by
  have h := track_inv hn plan hZ hp hp2 hQ0 T
  rw [hT, Q_empty, ind_pos rfl] at h
  omega


lemma evo_empty_of_finds {n T : ℕ} {plan : ℕ → Finset ℕ}
    (h : OMA.S_oeis_a301426.FindsWithin n T plan) {Z0 : Finset ℕ} (hZ : Z0 ⊆ Icc 1 n) :
    evo n plan Z0 T = ∅ := by
  by_contra hne
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨p, _, hrange, hadj, havoid⟩ := evo_walk plan hZ T r hr
  obtain ⟨t, htT, htp⟩ := h p (fun t ht => hrange t (by omega)) (fun t ht => hadj t (by omega))
  exact havoid t htT htp

lemma sum_odd (n : ℕ) : ∑ i ∈ Icc 1 n, (if i % 2 = 1 then 1 else 0) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs <;> omega

lemma sum_even (n : ℕ) : ∑ i ∈ Icc 1 n, (if i % 2 = 0 then 1 else 0) = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs <;> omega

/-- The odd rooms and the even rooms of the castle. -/
def oddRooms (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun r => r % 2 = 1)

def evenRooms (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun r => r % 2 = 0)

lemma Q_odd {n : ℕ} (hn : 2 ≤ n) : n ≤ Q n (oddRooms n) + 1 := by
  have h := Q_card hn (oddRooms n)
  have hc : (oddRooms n).card = (n + 1) / 2 := by
    unfold oddRooms
    rw [Finset.card_filter]
    exact sum_odd n
  have h1 := ind_le (1 ∈ oddRooms n)
  have hnn : ind (n ∈ oddRooms n) ≤ n % 2 := by
    by_cases hmem : n ∈ oddRooms n
    · rw [ind_pos hmem]
      unfold oddRooms at hmem
      rw [mem_filter] at hmem
      omega
    · rw [ind_neg hmem]
      omega
  omega

lemma Q_even {n : ℕ} (hn : 2 ≤ n) : n ≤ Q n (evenRooms n) + 1 := by
  have h := Q_card hn (evenRooms n)
  have hc : (evenRooms n).card = n / 2 := by
    unfold evenRooms
    rw [Finset.card_filter]
    exact sum_even n
  have h1 : ind (1 ∈ evenRooms n) = 0 := by
    apply ind_neg
    intro hmem
    unfold evenRooms at hmem
    rw [mem_filter] at hmem
    omega
  have hnn : ind (n ∈ evenRooms n) + n % 2 ≤ 1 := by
    by_cases hmem : n ∈ evenRooms n
    · rw [ind_pos hmem]
      unfold evenRooms at hmem
      rw [mem_filter] at hmem
      omega
    · rw [ind_neg hmem]
      omega
  omega

/-- Pure counting: if two tracks each need `n - 2` units, a night gives at most three searches
split between them, and `k` searches on one track are worth `u k`, then at least
`(n+1)/5 + (n+2)/5` nights are needed. -/
lemma nights_bound (n T : ℕ) (x y : ℕ → ℕ) (hxy : ∀ t, x t + y t ≤ 3)
    (hx : n ≤ (∑ t ∈ range T, u (x t)) + 2) (hy : n ≤ (∑ t ∈ range T, u (y t)) + 2) :
    (n + 1) / 5 + (n + 2) / 5 ≤ T := by
  have key : ∃ p q r31 r13 r30 r03 r11 r10 r01 r00 : ℕ,
      T = p + q + r31 + r13 + r30 + r03 + r11 + r10 + r01 + r00 ∧
      ∑ t ∈ range T, u (x t) = 5 * p + 3 * (r31 + r30) + (r13 + r11 + r10) ∧
      ∑ t ∈ range T, u (y t) = 5 * q + 3 * (r13 + r03) + (r31 + r11 + r01) := by
    clear hx hy
    induction T with
    | zero => exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by simp, by simp, by simp⟩
    | succ T ih =>
      obtain ⟨p, q, r31, r13, r30, r03, r11, r10, r01, r00, hT, hX, hY⟩ := ih
      have h := hxy T
      have hu0 : u 0 = 0 := by simp [u]
      have hu1 : u 1 = 1 := by simp [u]
      have hu2 : u 2 = 3 := by simp [u]
      have hu3 : u 3 = 5 := by simp [u]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hX, hY]
      have hxc : x T = 0 ∨ x T = 1 ∨ x T = 2 ∨ x T = 3 := by omega
      have hyc : y T = 0 ∨ y T = 1 ∨ y T = 2 ∨ y T = 3 := by omega
      rcases hxc with hx' | hx' | hx' | hx' <;> rcases hyc with hy' | hy' | hy' | hy' <;>
        rw [hx', hy'] <;> simp only [hu0, hu1, hu2, hu3] <;>
        first
        | (exfalso; omega)
        | exact ⟨p + 1, q, r31, r13, r30, r03, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q + 1, r31, r13, r30, r03, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31 + 1, r13, r30, r03, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13 + 1, r30, r03, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30 + 1, r03, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30, r03 + 1, r11, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30, r03, r11 + 1, r10, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30, r03, r11, r10 + 1, r01, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30, r03, r11, r10, r01 + 1, r00, by omega, by omega, by omega⟩
        | exact ⟨p, q, r31, r13, r30, r03, r11, r10, r01, r00 + 1, by omega, by omega, by omega⟩
  obtain ⟨p, q, r31, r13, r30, r03, r11, r10, r01, r00, hT, hX, hY⟩ := key
  rw [hX] at hx
  rw [hY] at hy
  clear hX hY hxy
  subst hT
  have hagg : 2 * n + (r31 + r13) + 2 * (r30 + r03) + 3 * r11 + 4 * (r10 + r01) + 5 * r00
      ≤ 5 * (p + q + r31 + r13 + r30 + r03 + r11 + r10 + r01 + r00) + 4 := by omega
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 | h5
  · omega
  · omega
  · omega
  · omega
  · by_contra hcon
    have hsl : r30 = 0 ∧ r03 = 0 ∧ r11 = 0 ∧ r10 = 0 ∧ r01 = 0 ∧ r00 = 0 ∧ r31 + r13 ≤ 1 := by
      omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hsl
    subst e1 e2 e3 e4 e5 e6
    have hc : (r31 = 0 ∧ r13 = 0) ∨ (r31 = 1 ∧ r13 = 0) ∨ (r31 = 0 ∧ r13 = 1) := by omega
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;> omega

/-- No plan with at most three rooms per night is certain to succeed in fewer nights. -/
lemma lower_bound {n T : ℕ} (hn : 2 ≤ n) {plan : ℕ → Finset ℕ} (hcard : ∀ t, (plan t).card ≤ 3)
    (h : OMA.S_oeis_a301426.FindsWithin n T plan) : (n + 1) / 5 + (n + 2) / 5 ≤ T := by
  have hXsub : oddRooms n ⊆ Icc 1 n := filter_subset _ _
  have hYsub : evenRooms n ⊆ Icc 1 n := filter_subset _ _
  have hXpar : ∀ r ∈ oddRooms n, r % 2 = 1 := fun r hr => (mem_filter.mp hr).2
  have hYpar : ∀ r ∈ evenRooms n, r % 2 = 0 := fun r hr => (mem_filter.mp hr).2
  have hX := track_bound hn plan hXsub hXpar (by omega) (Q_odd hn) T (evo_empty_of_finds h hXsub)
  have hY := track_bound hn plan hYsub hYpar (by omega) (Q_even hn) T (evo_empty_of_finds h hYsub)
  refine nights_bound n T (fun s => (evo n plan (oddRooms n) s ∩ plan s).card)
    (fun s => (evo n plan (evenRooms n) s ∩ plan s).card) ?_ hX hY
  intro t
  have hdisj : Disjoint (evo n plan (oddRooms n) t ∩ plan t)
      (evo n plan (evenRooms n) t ∩ plan t) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have a1 := evo_parity plan hXsub hXpar t r (mem_inter.mp h1).1
    have a2 := evo_parity plan hYsub hYpar t r (mem_inter.mp h2).1
    omega
  have hsub : (evo n plan (oddRooms n) t ∩ plan t) ∪ (evo n plan (evenRooms n) t ∩ plan t)
      ⊆ plan t := by
    intro r hr
    rw [mem_union, mem_inter, mem_inter] at hr
    rcases hr with h | h <;> exact h.2
  have h3 := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at h3
  have h4 := hcard t
  show (evo n plan (oddRooms n) t ∩ plan t).card + (evo n plan (evenRooms n) t ∩ plan t).card ≤ 3
  omega

/-! ### The search plans -/

lemma finds_mono {n n' T : ℕ} {plan : ℕ → Finset ℕ} (hnn : n ≤ n')
    (hf : OMA.S_oeis_a301426.FindsWithin n' T plan) :
    OMA.S_oeis_a301426.FindsWithin n T plan := by
  intro p hr ha
  exact hf p (fun t ht => ⟨(hr t ht).1, le_trans (hr t ht).2 hnn⟩) ha

/-- The princess changes the parity of her room every night. -/
lemma walk_parity {T : ℕ} {p : ℕ → ℕ}
    (ha : ∀ t, t + 1 < T → (p (t + 1) = p t + 1 ∨ p (t + 1) + 1 = p t)) :
    ∀ t, t < T → (p t + t) % 2 = p 0 % 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    rcases ha t ht with h | h <;> omega

/-- Plan for `5m + 2` rooms in `2m` nights: sweep up with the rooms `5t+2, 5t+4, 5t+6`,
then the same nights in reverse order. -/
def planA (m t : ℕ) : Finset ℕ :=
  if t < m then {5 * t + 2, 5 * t + 4, 5 * t + 6}
  else {5 * (2 * m - 1 - t) + 2, 5 * (2 * m - 1 - t) + 4, 5 * (2 * m - 1 - t) + 6}

lemma planA_card (m t : ℕ) : (planA m t).card ≤ 3 := by
  unfold planA
  split_ifs <;> exact Finset.card_le_three

lemma findsA (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_oeis_a301426.FindsWithin (5 * m + 2) (2 * m) (planA m) := by
  intro p hr ha
  by_contra hcon
  have hno : ∀ t, t < 2 * m → p t ∉ planA m t := by
    intro t ht hmem
    exact hcon ⟨t, ht, hmem⟩
  have hpar := walk_parity ha
  have h0 := hr 0 (by omega)
  have hpc : p 0 % 2 = 0 ∨ p 0 % 2 = 1 := by omega
  rcases hpc with hev | hod
  · have claim : ∀ t, t < m → 5 * t + 2 ≤ p t := by
      intro t
      induction t with
      | zero =>
        intro _
        omega
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hno t (by omega)
        have h3 := hpar t (by omega)
        unfold planA at h2
        rw [if_pos (by omega), mem_insert, mem_insert, mem_singleton] at h2
        rcases ha t (by omega) with h | h <;> omega
    have h1 := claim (m - 1) (by omega)
    have h2 := hno (m - 1) (by omega)
    have h3 := hpar (m - 1) (by omega)
    have h4 := hr (m - 1) (by omega)
    unfold planA at h2
    rw [if_pos (by omega), mem_insert, mem_insert, mem_singleton] at h2
    omega
  · have claim : ∀ j, j < m → p (m + j) ≤ 5 * (m - j) + 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        have h1 := hr m (by omega)
        have h3 := hpar m (by omega)
        have e : m + 0 = m := rfl
        rw [e]
        omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hno (m + j) (by omega)
        have h3 := hpar (m + j) (by omega)
        unfold planA at h2
        rw [if_neg (by omega), mem_insert, mem_insert, mem_singleton] at h2
        have e : m + (j + 1) = m + j + 1 := rfl
        rw [e]
        rcases ha (m + j) (by omega) with h | h <;> omega
    have h1 := claim (m - 1) (by omega)
    have h2 := hno (m + (m - 1)) (by omega)
    have h3 := hpar (m + (m - 1)) (by omega)
    have h4 := hr (m + (m - 1)) (by omega)
    unfold planA at h2
    rw [if_neg (by omega), mem_insert, mem_insert, mem_singleton] at h2
    omega

/-- Plan for `5m + 3` rooms in `2m + 1` nights: sweep up, one mixed night at the top, sweep down. -/
def planB (m t : ℕ) : Finset ℕ :=
  if t < m then {5 * t + 2, 5 * t + 4, 5 * t + 6}
  else if t = m then {5 * m + 1, 5 * m + 2, 5 * m + 3}
  else {5 * (2 * m - t) + 1, 5 * (2 * m - t) + 3, 5 * (2 * m - t) + 5}

lemma planB_card (m t : ℕ) : (planB m t).card ≤ 3 := by
  unfold planB
  split_ifs <;> exact Finset.card_le_three

lemma findsB (m : ℕ) :
    OMA.S_oeis_a301426.FindsWithin (5 * m + 3) (2 * m + 1) (planB m) := by
  intro p hr ha
  by_contra hcon
  have hno : ∀ t, t < 2 * m + 1 → p t ∉ planB m t := by
    intro t ht hmem
    exact hcon ⟨t, ht, hmem⟩
  have hpar := walk_parity ha
  have h0 := hr 0 (by omega)
  have hpc : p 0 % 2 = 0 ∨ p 0 % 2 = 1 := by omega
  rcases hpc with hev | hod
  · have claim : ∀ t, t ≤ m → 5 * t + 2 ≤ p t := by
      intro t
      induction t with
      | zero =>
        intro _
        omega
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hno t (by omega)
        have h3 := hpar t (by omega)
        unfold planB at h2
        rw [if_pos (by omega), mem_insert, mem_insert, mem_singleton] at h2
        rcases ha t (by omega) with h | h <;> omega
    have h1 := claim m (le_refl m)
    have h2 := hno m (by omega)
    have h3 := hpar m (by omega)
    have h4 := hr m (by omega)
    unfold planB at h2
    rw [if_neg (by omega), if_pos rfl, mem_insert, mem_insert, mem_singleton] at h2
    omega
  · have hm0 : p m + 1 ≤ 5 * m := by
      have h2 := hno m (by omega)
      have h3 := hpar m (by omega)
      have h4 := hr m (by omega)
      unfold planB at h2
      rw [if_neg (by omega), if_pos rfl, mem_insert, mem_insert, mem_singleton] at h2
      omega
    have hm1 : 1 ≤ m := by
      have h4 := hr m (by omega)
      omega
    have claim : ∀ j, 1 ≤ j → j ≤ m → p (m + j) ≤ 5 * (m - j) + 5 := by
      intro j
      induction j with
      | zero =>
        intro h
        omega
      | succ j ih =>
        intro _ hj
        have e : m + (j + 1) = m + j + 1 := rfl
        rw [e]
        by_cases hj0 : j = 0
        · subst hj0
          have e0 : m + 0 = m := rfl
          rw [e0]
          rcases ha m (by omega) with h | h <;> omega
        · have h1 := ih (by omega) (by omega)
          have h2 := hno (m + j) (by omega)
          have h3 := hpar (m + j) (by omega)
          unfold planB at h2
          rw [if_neg (by omega), if_neg (by omega), mem_insert, mem_insert, mem_singleton] at h2
          rcases ha (m + j) (by omega) with h | h <;> omega
    have h1 := claim m hm1 (le_refl m)
    have h2 := hno (m + m) (by omega)
    have h3 := hpar (m + m) (by omega)
    have h4 := hr (m + m) (by omega)
    unfold planB at h2
    rw [if_neg (by omega), if_neg (by omega), mem_insert, mem_insert, mem_singleton] at h2
    omega

lemma upper_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ plan : ℕ → Finset ℕ, (∀ t, (plan t).card ≤ 3) ∧
      OMA.S_oeis_a301426.FindsWithin n ((n + 1) / 5 + (n + 2) / 5) plan := by
  by_cases h3 : n % 5 = 3
  · refine ⟨planB (n / 5), planB_card _, ?_⟩
    have e1 : (n + 1) / 5 + (n + 2) / 5 = 2 * (n / 5) + 1 := by omega
    rw [e1]
    exact finds_mono (by omega) (findsB (n / 5))
  · by_cases h4 : n % 5 = 4
    · refine ⟨planA (n / 5 + 1), planA_card _, ?_⟩
      have e1 : (n + 1) / 5 + (n + 2) / 5 = 2 * (n / 5 + 1) := by omega
      rw [e1]
      exact finds_mono (by omega) (findsA (n / 5 + 1) (by omega))
    · refine ⟨planA (n / 5), planA_card _, ?_⟩
      have e1 : (n + 1) / 5 + (n + 2) / 5 = 2 * (n / 5) := by omega
      rw [e1]
      exact finds_mono (by omega) (findsA (n / 5) (by omega))

/-- The answer: for `n ≥ 3` rooms, three knights need exactly `⌊(n+1)/5⌋ + ⌊(n+2)/5⌋` nights. -/
theorem a_eq (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_oeis_a301426.a n = (n + 1) / 5 + (n + 2) / 5 := by
  unfold OMA.S_oeis_a301426.a
  apply IsLeast.csInf_eq
  constructor
  · exact upper_bound n hn
  · rintro T ⟨plan, hc, hf⟩
    exact lower_bound (by omega) hc hf

lemma sum_mod5 (n : ℕ) : ∑ k ∈ Icc 1 n, k % 5 = 10 * (n / 5) +
    (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3
      else if n % 5 = 3 then 6 else 10) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs <;> omega

lemma A194222_eq (n : ℕ) : OMA.S_oeis_a301426.A194222 n = (n + 1) / 5 + (n + 2) / 5 := by
  unfold OMA.S_oeis_a301426.A194222
  have h1 : ∀ k : ℕ, Int.fract ((k : ℚ) / 5) = ((k % 5 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by
    intro k
    have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℚ) (m := k) (n := 5)
    simpa using h
  have h2 : ∑ k ∈ Icc 1 n, Int.fract ((k : ℚ) / 5)
      = ((∑ k ∈ Icc 1 n, k % 5 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => h1 k)
  rw [h2, Nat.floor_div_eq_div, sum_mod5]
  split_ifs <;> omega

end PrincessProof

theorem OMA.solution : type_of% @OMA.S_oeis_a301426.main := by
  constructor
  · intro n hn
    rw [PrincessProof.a_eq n hn]
    split_ifs <;> omega
  · intro n hn
    rw [PrincessProof.a_eq n (by omega), PrincessProof.A194222_eq]
