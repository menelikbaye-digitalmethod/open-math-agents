import OMAStatements.S_oeis_a333574

namespace OMA.S_oeis_a333574

-- A cut with no selected rail separates the rows on its two sides.
private theorem cut_nonzero {g : Mask} {n i : ℕ} (h : Connected g n)
    (hi : 0 < i) (hin : i < n) : g.left i = true ∨ g.right i = true := by
  by_contra! hz
  let f : ℕ → Bool → Bool := fun j _ => decide (j < i)
  have hf : Compatible g f := by
    refine ⟨fun j _ => rfl, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ i := by rintro rfl; simp_all
      dsimp [f]
      exact Bool.decide_congr (by omega)
    · intro j hj
      have hne : j ≠ i := by rintro rfl; simp_all
      dsimp [f]
      exact Bool.decide_congr (by omega)
  have he := h f hf 0 (by omega) i hin false false
  simp [f, hi] at he

private def inside (p q i : ℕ) : Prop := p < i ∧ i ≤ q

private instance (p q i : ℕ) : Decidable (inside p q i) :=
  inferInstanceAs (Decidable (p < i ∧ i ≤ q))

private def rails (g : Mask) (i : ℕ) : ℕ :=
  (g.left i).toNat + (g.right i).toNat

private theorem rails_bounds (g : Mask) (i : ℕ) : rails g i ≤ 2 := by
  unfold rails
  cases g.left i <;> cases g.right i <;> decide

private theorem rails_pos {g : Mask} {n i : ℕ} (h : Connected g n)
    (hi : 0 < i) (hin : i < n) : 0 < rails g i := by
  rcases cut_nonzero h hi hin with hl | hr
  · simp [rails, hl]
  · simp [rails, hr]

-- The sum of the two degrees determines how cut parity changes at a row.
private theorem rails_parity {g : Mask} {n p q : ℕ} (hpq : p ≤ q)
    (hs : Supported g n) (hd : Degrees g n p q) (i : ℕ) (hi : i ≤ n) :
    rails g i % 2 = if inside p q i then 1 else 0 := by
  induction i with
  | zero =>
    obtain ⟨hl, hr⟩ := hs.1 0 (Or.inl rfl)
    simp [rails, hl, hr, inside]
  | succ i ih =>
    specialize ih (by omega)
    obtain ⟨hl, hr⟩ := hd i (by omega)
    unfold rails at *
    have ht (b : ℕ) : (if p < b ∧ b ≤ q then 1 else 0 : ℕ) =
        (if p < b then 1 else 0) - (if q < b then 1 else 0) := by
      split_ifs <;> omega
    rw [show (if inside p q i then 1 else 0 : ℕ) =
      (if p < i then 1 else 0) - (if q < i then 1 else 0) from ht i] at ih
    rw [show (if inside p q (i+1) then 1 else 0 : ℕ) =
      (if p < i+1 then 1 else 0) - (if q < i+1 then 1 else 0) from ht (i+1)]
    split_ifs at * <;> omega

private theorem rails_fixed {g : Mask} {n p q : ℕ} (hpq : p ≤ q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n)
    (i : ℕ) :
    rails g i = if 0 < i ∧ i < n then if inside p q i then 1 else 2 else 0 := by
  split
  · rename_i h
    have hpos := rails_pos hc h.1 h.2
    have hb := rails_bounds g i
    have hp := rails_parity hpq hs hd i (by omega)
    split at hp <;> simp_all <;> omega
  · rename_i h
    obtain ⟨hl, hr⟩ := hs.1 i (by omega)
    simp [rails, hl, hr]

private theorem toNat_injective : Function.Injective Bool.toNat := by
  intro a b
  cases a <;> cases b <;> decide

-- The cut totals determine the rungs, then either rail is recovered row by row.
private theorem paths_subsingleton {n : ℕ} (p q : Fin n) (hpq : p ≤ q) :
    Subsingleton (Paths n p q) := by
  constructor
  intro ⟨g, hs, hd, hc⟩ ⟨g', hs', hd', hc'⟩
  have hsum (i : ℕ) : rails g i = rails g' i := by
    rw [rails_fixed hpq hs hd hc, rails_fixed hpq hs' hd' hc']
  have hrg (i : ℕ) : (g.rung i).toNat = (g'.rung i).toNat := by
    by_cases hi : i < n
    · have h₁ := hsum i
      have h₂ := hsum (i+1)
      obtain ⟨hl, hr⟩ := hd i hi
      obtain ⟨hl', hr'⟩ := hd' i hi
      unfold rails at h₁ h₂
      omega
    · rw [hs.2 i (by omega), hs'.2 i (by omega)]
  have hleft (i : ℕ) : (g.left i).toNat = (g'.left i).toNat := by
    induction i with
    | zero => rw [(hs.1 0 (Or.inl rfl)).1, (hs'.1 0 (Or.inl rfl)).1]
    | succ i ih =>
      by_cases hi : i < n
      · have hl := (hd i hi).1
        have hl' := (hd' i hi).1
        have h := hrg i
        omega
      · rw [(hs.1 _ (Or.inr (by omega))).1, (hs'.1 _ (Or.inr (by omega))).1]
  change (⟨g, _⟩ : {g : Mask // Supported g n ∧ Degrees g n p q ∧ Connected g n}) = ⟨g', _⟩
  apply Subtype.ext
  change g = g'
  cases g
  cases g'
  congr 1
  · funext i
    exact toNat_injective (hleft i)
  · funext i
    apply toNat_injective
    have h := hsum i
    have h' := hleft i
    unfold rails at h
    dsimp at h h'
    omega
  · funext i
    exact toNat_injective (hrg i)

private def cutDiff (g : Mask) (i : ℕ) : ℤ :=
  (g.left i).toNat - (g.right i).toNat

private theorem diff_zero {g : Mask} {i : ℕ} (h : rails g i = 0 ∨ rails g i = 2) :
    cutDiff g i = 0 := by
  unfold rails at h
  unfold cutDiff
  cases hl : g.left i <;> cases hr : g.right i <;> simp_all

private theorem diff_inside {g : Mask} {n p q : ℕ} (hpq : p < q) (hq : q < n)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n)
    (i : ℕ) (h : inside p q i) :
    cutDiff g i = if i%2 = p%2 then 1 else -1 := by
  induction i with
  | zero => simp [inside] at h
  | succ i ih =>
    have hh := h
    simp only [inside] at hh
    obtain ⟨hl, hr⟩ := hd i (by omega)
    have hneq : i ≠ q := by omega
    by_cases he : i = p
    · have hz : cutDiff g i = 0 := by
        apply diff_zero
        rw [rails_fixed hpq.le hs hd hc]
        have hn : ¬ inside p q i := by simp [inside, he]
        rw [if_neg hn]; split <;> simp
      have ho : (i+1)%2 ≠ p%2 := by omega
      simp only [if_neg hneq] at hr
      simp only [if_pos he] at hl
      simp only [cutDiff] at hz ⊢
      simp only [if_neg ho]
      omega
    · specialize ih ⟨by omega, by omega⟩
      simp only [if_neg he] at hl
      simp only [if_neg hneq] at hr
      simp only [cutDiff] at ih ⊢
      split_ifs at ih ⊢ <;> omega

private theorem endpoints_necessary {n : ℕ} {p q : Fin n} (hpq : p ≤ q)
    (x : Paths n p q) :
    ((p : ℕ) < q ∧ (p : ℕ)%2 = (q : ℕ)%2) ∨
      (p = q ∧ ((p : ℕ) = 0 ∨ (p : ℕ)+1 = n)) := by
  obtain ⟨g, hs, hd, hc⟩ := x
  by_cases he : p = q
  · subst q
    right
    refine ⟨rfl, ?_⟩
    by_contra! hn
    have h₁ := rails_fixed hpq hs hd hc p
    have h₂ := rails_fixed hpq hs hd hc (p+1)
    have hp := p.isLt
    have ha : 0 < (p : ℕ) ∧ (p : ℕ) < n := ⟨by omega, hp⟩
    have hb : 0 < (p : ℕ)+1 ∧ (p : ℕ)+1 < n := ⟨by omega, by omega⟩
    simp [ha, hb, inside] at h₁ h₂
    obtain ⟨hl, hr⟩ := hd p hp
    simp at hl hr
    unfold rails at h₁ h₂
    omega
  · left
    have hh : (p : ℕ) < q := show p < q from lt_of_le_of_ne hpq he
    refine ⟨hh, ?_⟩
    have hz : cutDiff g ((q : ℕ)+1) = 0 := by
      apply diff_zero
      rw [rails_fixed hh.le hs hd hc]
      simp only [inside, Nat.not_succ_le_self, and_false, if_false]
      split <;> simp
    have hq := q.isLt
    have ht := diff_inside hh hq hs hd hc q ⟨hh, le_rfl⟩
    obtain ⟨hl, hr⟩ := hd q hq
    have hne : (q : ℕ) ≠ (p : ℕ) := by omega
    simp [hne] at hl hr
    simp only [cutDiff] at ht hz
    split_ifs at ht <;> omega

-- Double cuts run from the boundaries to the endpoints. Between the endpoints
-- the selected rail alternates, with a rung joining adjacent single cuts.
private def model (n p q : ℕ) : Mask where
  left i := decide ((0 < i ∧ i < n) ∧ (¬ inside p q i ∨ i % 2 = p % 2))
  right i := decide ((0 < i ∧ i < n) ∧ (¬ inside p q i ∨ i % 2 ≠ p % 2))
  rung i := decide (i < n ∧
    ((p < i ∧ i < q) ∨ ((i = 0 ∨ i + 1 = n) ∧ (p ≠ q ∨ i ≠ p ∨ n = 1))))

private theorem model_supported (n p q : ℕ) : Supported (model n p q) n := by
  constructor
  · intro i hi
    have hh : ¬(0 < i ∧ i < n) := by omega
    simp [model, hh]
  · intro i hi
    simp [model, show ¬ i < n by omega]

private theorem model_degrees {n p q : ℕ} (hp : p < n) (hq : q < n)
    (h : (p < q ∧ p%2=q%2) ∨ (p=q ∧ (p=0 ∨ p+1=n))) :
    Degrees (model n p q) n p q := by
  intro i hi
  have bd (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
    by_cases hp : P <;> simp [hp]
  simp only [model, bd]
  constructor <;> split_ifs <;> simp only [inside] at * <;> omega

private theorem model_double {n p q i : ℕ} (hi : 0 < i) (hin : i < n)
    (ho : ¬inside p q i) :
    (model n p q).left i = true ∧ (model n p q).right i = true := by
  simp [model, hi, hin, ho]

private theorem model_nonzero {n p q i : ℕ} (hi : 0 < i) (hin : i < n) :
    (model n p q).left i = true ∨ (model n p q).right i = true := by
  by_cases he : i%2=p%2
  · left
    simp [model, hi, hin, he]
  · right
    simp [model, hi, hin, he]

private theorem model_connected {n p q : ℕ} (_hp : p < n) (hq : q < n)
    (h : p < q ∨ (p=q ∧ (p=0 ∨ p+1=n))) : Connected (model n p q) n := by
  intro f hf
  have across (i : ℕ) (hi : 0 < i) (hin : i < n) (ho : ¬inside p q i) :
      f (i-1) false = f (i-1) true ↔ f i false = f i true := by
    obtain ⟨hl, hr⟩ := model_double hi hin ho
    rw [hf.2.1 i hl, hf.2.2 i hr]
  have low (i : ℕ) (hi : i < n) (ho : i ≤ p)
      (h0 : f 0 false = f 0 true) : f i false = f i true := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      apply (across (i+1) (by omega) hi (by simp [inside]; omega)).mp
      simpa using ih (by omega) (by omega)
  have high (i : ℕ) (hi : i < n) (ho : q ≤ i)
      (hn : f (n-1) false = f (n-1) true) : f i false = f i true := by
    induction hd : (n-1-i) using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases he : i = n-1
      · simpa [he] using hn
      · have h' := ih (n-1-(i+1)) (by omega) (i+1) (by omega) (by omega) rfl
        simpa using (across (i+1) (by omega) (by omega) (by simp [inside]; omega)).mpr h'
  have uniform (i : ℕ) (hi : i < n) : f i false = f i true := by
    rcases h with hlt | ⟨rfl, hz | hz⟩
    · by_cases hlo : i ≤ p
      · exact low i hi hlo (hf.1 0 (by simp [model, show 0 < n by omega, show p ≠ q by omega]))
      · by_cases hhi : q ≤ i
        · exact high i hi hhi (hf.1 (n-1) (by
            simp [model, show n-1 < n by omega, show n-1+1=n by omega, show p ≠ q by omega]))
        · exact hf.1 i (by simp [model, hi, show p < i by omega, show i < q by omega])
    · apply high i hi (by omega)
      apply hf.1
      by_cases hn : n = 1
      · simp [model, hn]
      · simp [model, show n-1 < n by omega, show n-1+1=n by omega, show n-1 ≠ p by omega]
    · apply low i hi (by omega)
      apply hf.1
      by_cases hn : n = 1
      · simp [model, hn]
      · simp [model, show 0 < n by omega, show 0 ≠ p by omega]
  have base (i : ℕ) (hi : i < n) : f i false = f 0 false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      specialize ih (by omega)
      rcases model_nonzero (p := p) (q := q) (by omega) hi with hl | hr
      · exact (hf.2.1 (i+1) hl).symm.trans ih
      · rw [uniform (i+1) hi, ← hf.2.2 (i+1) hr]
        exact (uniform i (by omega)).symm.trans ih
  intro i hi j hj b c
  have all (i : ℕ) (hi : i < n) (b : Bool) : f i b = f 0 false := by
    cases b
    · exact base i hi
    · exact (uniform i hi).symm.trans (base i hi)
  exact (all i hi b).trans (all j hj c).symm

private def swap (g : Mask) : Mask := ⟨g.right, g.left, g.rung⟩

private def flipPaths {n : ℕ} {p q : Fin n} : Paths n p q → Paths n q p := by
  intro ⟨g, h⟩
  have hs := h.1
  have hd := h.2.1
  have hc := h.2.2
  refine ⟨swap g, ⟨?_, hs.2⟩, ?_, ?_⟩
  · intro i hi
    exact (hs.1 i hi).symm
  · intro i hi
    exact (hd i hi).symm
  · intro f hf i hi j hj b c
    let f' := fun r t => f r (!t)
    have hf' : Compatible g f' :=
      ⟨fun r hr => (hf.1 r hr).symm, hf.2.2, hf.2.1⟩
    simpa [f'] using hc f' hf' i hi j hj (!b) (!c)

private def swapPaths {n : ℕ} (p q : Fin n) : Paths n p q ≃ Paths n q p :=
  ⟨flipPaths, flipPaths, by rintro ⟨⟨_,_,_⟩,_⟩; rfl, by rintro ⟨⟨_,_,_⟩,_⟩; rfl⟩

private def off (p q : ℕ) : ℕ :=
  if p ≠ q ∧ p%2=q%2 then 1 else 0

private def diag (n p : ℕ) : ℕ :=
  if p=0 ∨ p+1=n then 1 else 0

private theorem path_card {n : ℕ} (p q : Fin n) :
    Nat.card (Paths n p q) = off p q + (if p=q then diag n p else 0) := by
  have ordered (p q : Fin n) (hle : p ≤ q) :
      Nat.card (Paths n p q) = off p q + (if p=q then diag n p else 0) := by
    let := paths_subsingleton p q hle
    have he : ((p : ℕ) < q ∧ (p : ℕ)%2=(q : ℕ)%2) ∨
        (p=q ∧ ((p : ℕ)=0 ∨ (p : ℕ)+1=n)) ↔
        off p q + (if p=q then diag n p else 0) = 1 := by
      have hn : (p : ℕ) ≤ q := hle
      have hh : (p : ℕ) = q ↔ p = q := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
      unfold off diag
      by_cases hpq : p=q
      · subst q
        split_ifs <;> simp_all
      · have hlt : (p : ℕ) < q := by omega
        have hne : (p : ℕ) ≠ q := by omega
        simp [hpq, hne, hlt]
    by_cases h : Nonempty (Paths n p q)
    · rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, h⟩]
      exact (he.mp (endpoints_necessary hle h.some)).symm
    · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))]
      have ht : ¬ (off p q + (if p=q then diag n p else 0)) = 1 := by
        intro hh
        rcases he.mpr hh with hpq | ⟨rfl, hp⟩
        · exact h ⟨⟨model n p q, model_supported n p q,
            model_degrees p.isLt q.isLt (Or.inl hpq),
            model_connected p.isLt q.isLt (Or.inl hpq.1)⟩⟩
        · exact h ⟨⟨model n p p, model_supported n p p,
            model_degrees p.isLt p.isLt (Or.inr ⟨rfl, hp⟩),
            model_connected p.isLt p.isLt (Or.inr ⟨rfl, hp⟩)⟩⟩
      unfold off diag at *
      split_ifs at * <;> omega
  rcases le_total p q with h | h
  · exact ordered p q h
  · rw [Nat.card_congr (swapPaths p q), ordered q p h]
    by_cases he : p=q
    · subst q
      rfl
    · have he' : q ≠ p := Ne.symm he
      simp [off, he, he', eq_comm]

open Finset

private def parityPrefix (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if i % 2 = n % 2 then 1 else 0

private theorem parityPrefix_eq (n : ℕ) : parityPrefix n = n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [parityPrefix]
  | one => simp [parityPrefix]
  | more n ih _ =>
    have he : (n+2)%2=n%2 := by omega
    have hn : (n+1)%2 ≠ n%2 := by omega
    unfold parityPrefix at *
    rw [he, sum_range_succ, sum_range_succ]
    simp [hn, ih]

-- Extending the ladder adds two ordered pairs per earlier row of matching parity.
private theorem off_count (n : ℕ) :
    (∑ p ∈ range n, ∑ q ∈ range n, off p q) = 2 * before n := by
  induction n with
  | zero => simp [before]
  | succ n ih =>
    have h₁ : (∑ p ∈ range n, off p n) = parityPrefix n := by
      apply sum_congr rfl
      intro p hp
      simp [off, show p ≠ n by have := mem_range.mp hp; omega]
    have h₂ : (∑ q ∈ range n, off n q) = parityPrefix n := by
      apply sum_congr rfl
      intro q hq
      simp [off, show n ≠ q by have := mem_range.mp hq; omega, eq_comm]
    unfold before at *
    rw [sum_range_succ]
    simp_rw [sum_range_succ (off _)]
    rw [sum_add_distrib, ih, h₁, h₂, sum_range_succ, parityPrefix_eq]
    simp [off]
    omega

private theorem ladder_formula (n : ℕ) (hn : 0 < n) :
    ladderCount n = 2 * before n + if n = 1 then 1 else 2 := by
  classical
  unfold ladderCount
  have hd (p : Fin n) : (∑ q : Fin n, if p=q then diag n p else 0) = diag n p := by
    simp
  simp only [path_card, sum_add_distrib, hd]
  simp_rw [Fin.sum_univ_eq_sum_range (off _)]
  rw [Fin.sum_univ_eq_sum_range (fun p => ∑ q ∈ range n, off p q),
      Fin.sum_univ_eq_sum_range (diag n)]
  rw [off_count]
  congr 1
  by_cases he : n=1
  · subst n
    simp [diag]
  · rw [if_neg he]
    have hd (p : ℕ) (hp : p ∈ range n) :
        diag n p = (if p = 0 then 1 else 0) + (if p = n-1 then 1 else 0) := by
      unfold diag
      split_ifs <;> omega
    rw [sum_congr rfl hd, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp [mem_range, hn, show n-1 < n by omega]

private theorem before_square (m : ℕ) :
    4 * before (m+1) + 1 = m*m + (m+1)%2 := by
  induction m with
  | zero => simp [before]
  | succ m ih =>
    have hs : before (m+1+1) = before (m+1) + (m+1)/2 :=
      sum_range_succ (fun j => j / 2) (m+1)
    have hp : 4*((m+1)/2) + (m+1)%2 = 2*m+1+(m+1+1)%2 := by omega
    change 4 * before (m+1+1) + 1 = (m+1)*(m+1) + (m+1+1)%2
    rw [hs]
    nlinarith

private theorem partition_formula (k : ℕ) :
    partitionEntry k (Nat.sqrt (2*k-1)) ↔
      k=1 ∨ ∃ n : ℕ, 2 ≤ n ∧ k=2*before n+2 := by
  have lower (n : ℕ) (hn : 2 ≤ n) :
      (n-1)*(n-1) ≤ 4*before n+1 := by
    have h := before_square (n-1)
    rw [show n-1+1=n by omega] at h
    omega
  have even_pos (n : ℕ) (hn : 2 ≤ n) :
      n-1 = Nat.sqrt (2*(2*before n+2)-1) := by
    rw [Nat.eq_sqrt]
    have h := before_square (n-1)
    rw [show n-1+1=n by omega] at h
    have hb : n%2 ≤ 1 := by omega
    have he : 2*(2*before n+2)-1 = 4*before n+3 := by omega
    rw [he]
    constructor
    · have := lower n hn
      omega
    · by_cases ht : n=2
      · subst n
        decide
      · have ha : 2 ≤ n-1 := by omega
        generalize n-1 = m at h ha ⊢
        nlinarith
  constructor
  · rintro ⟨n,s,hn,hs,ht,⟨hk,hv⟩ | ⟨hk,hv⟩⟩
    · by_cases he : n=2
      · have hse : s=1 := by omega
        rw [he, hse] at hk
        left
        simpa [before, sum_range_succ] using hk
      · have hsmall : s < n-1 := by omega
        have hbig : n-1 ≤ Nat.sqrt (2*k-1) :=
          Nat.le_sqrt.mpr (by have := lower n hn; omega)
        omega
    · by_cases he : s=1
      · right
        exact ⟨n, hn, by omega⟩
      · have hsmall : n-s < n-1 := by omega
        have hbig : n-1 ≤ Nat.sqrt (2*k-1) :=
          Nat.le_sqrt.mpr (by have := lower n hn; omega)
        omega
  · rintro (rfl | ⟨n,hn,rfl⟩)
    · exact ⟨2, 1, by decide, by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
    · exact ⟨n, 1, hn, by decide, by omega, Or.inr ⟨by omega, (even_pos n hn).symm⟩⟩

end OMA.S_oeis_a333574

theorem OMA.solution : type_of% @OMA.S_oeis_a333574.main := by
  intro k
  open OMA.S_oeis_a333574 in
  rw [partition_formula]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [ladder_formula n hn] at h
    by_cases he : n = 1
    · subst n
      left
      simpa [before, Finset.sum_range_succ] using h.symm
    · right
      exact ⟨n, by omega, by simpa [he] using h.symm⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · refine ⟨1, by decide, ?_⟩
      rw [ladder_formula 1 (by decide)]
      simp [before]
    · exact ⟨n, by omega, by rw [ladder_formula n (by omega), if_neg (by omega)]⟩
