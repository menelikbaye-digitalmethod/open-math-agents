import OMAReductions.R_oeis_a006093_R2_H2_R2

/-!
The two endpoint inequalities place the intervals of scaled denominators
in overlapping ranges. As the later list is longer, one of its scaled
values is absent from the earlier list. Prime-power repetition makes
its denominator divide the product of the nonzero differences from
all the other scaled values. This gives a bound using only the two
internal spans and the lengths, independently of the separation.
-/

open Finset

namespace OMA.R_oeis_a006093_R2_H2_R2_H1_R1

private theorem width_of_overlap {l u v z x y : ℕ}
    (hlu : l ≤ u) (hvz : v ≤ z) (hlz : l < z) (hvu : v < u)
    (hx : l ≤ x ∧ x ≤ u ∨ v ≤ x ∧ x ≤ z)
    (hy : l ≤ y ∧ y ≤ u ∨ v ≤ y ∧ y ≤ z) :
    x-y+(y-x) ≤ (u-l)+(z-v) := by
  rcases hx with h | h <;> rcases hy with g | g <;> omega

private theorem pivot_bound {A B : Finset ℕ} {w f : ℕ → ℕ} {W : ℕ}
    (hab : A.card < B.card) (inject : Set.InjOn f (B : Set ℕ))
    (scale : ∀ l ∈ A ∪ B, w l ∣ f l)
    (span : ∀ k ∈ B, ∀ l ∈ A ∪ B, f k-f l+(f l-f k) ≤ W)
    (rep : ∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ A ∪ B → 0 < e → q^e ∣ w k →
      ∃ l ∈ A ∪ B, l ≠ k ∧ q^e ∣ w l) :
    ∃ k ∈ B, w k ≤ W ^ ((A ∪ B).card-1) := by
  classical
  have hc : (A.image f).card < (B.image f).card := by
    rw [card_image_of_injOn inject]
    exact card_image_le.trans_lt hab
  obtain ⟨v,hv,hout⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  have hku : k ∈ A ∪ B := mem_union_right _ hk
  let T := (A ∪ B).erase k
  let gap (l : ℕ) := f k-f l+(f l-f k)
  have pos (l : ℕ) (hl : l ∈ T) : 0 < gap l := by
    have hle := mem_erase.mp hl
    have different : f l ≠ f k := by
      intro eq
      rcases mem_union.mp hle.2 with ha | hb
      · exact hout (mem_image.mpr ⟨l,ha,eq⟩)
      · exact hle.1 (inject hb hk eq)
    dsimp [gap]
    omega
  have dd : w k ∣ ∏ l ∈ T, gap l := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q e prime power
    by_cases he : e = 0
    · simp [he]
    obtain ⟨l,hl,hlk,pl⟩ := rep q prime e k hku (Nat.pos_of_ne_zero he) power
    have p1 := power.trans (scale k hku)
    have p2 := pl.trans (scale l hl)
    have pd : q^e ∣ gap l := dvd_add (Nat.dvd_sub p1 p2) (Nat.dvd_sub p2 p1)
    exact pd.trans (dvd_prod_of_mem gap (mem_erase.mpr ⟨hlk,hl⟩))
  refine ⟨k,hk,?_⟩
  calc
    w k ≤ ∏ l ∈ T, gap l := Nat.le_of_dvd (Finset.prod_pos pos) dd
    _ ≤ ∏ _l ∈ T, W := Finset.prod_le_prod' fun l hl => span k hk l (mem_erase.mp hl).2
    _ = W ^ ((A ∪ B).card-1) := by simp [T,hku]

def H1 : Prop :=
  ∀ d i j s t : ℕ, 0 < d → 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i j ∪ Icc s t
  let L := U.lcm a
  (t-s+1) * (a j - a i) ≤ (j-i+1) * (a t - a s) →
  a s ≤ (2 * ((j-i+1) * (a t - a s))) ^ (j-i+(t-s)+1) →
  (t-s+1) * a i < (j-i+1) * a t →
  (j-i+1) * a s < (t-s+1) * a j →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  (∑ k ∈ Icc i j, L / a k) = ∑ k ∈ Icc s t, L / a k →
  d = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10

def H2 : Prop :=
  ∀ d i j s t : ℕ, 0 < d → 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i j ∪ Icc s t
  let L := U.lcm a
  (j-i+1) * (a t - a s) < (t-s+1) * (a j - a i) →
  a s ≤ (2 * ((t-s+1) * (a j - a i))) ^ (j-i+(t-s)+1) →
  (t-s+1) * a i < (j-i+1) * a t →
  (j-i+1) * a s < (t-s+1) * a j →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  (∑ k ∈ Icc i j, L / a k) = ∑ k ∈ Icc s t, L / a k →
  d = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R2.H1 := by
  classical
  intro left right d i j s t hd hi hij hjs hst hlen
  let A := Icc i j
  let B := Icc s t
  let w (l : ℕ) := Nat.nth Nat.Prime (l-1) + d
  let a := j-i+1
  let b := t-s+1
  let f (l : ℕ) := if l ∈ A then b*w l else a*w l
  let W := b*(w j-w i)+a*(w t-w s)
  intro den region common h1 h2 rep parity eqsum
  have hmon {x y : ℕ} (h : x ≤ y) : w x ≤ w y :=
    Nat.add_le_add_right ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.sub_le_sub_right h 1)) d
  have ac : A.card = a := by simp only [A,Nat.card_Icc,a]; omega
  have bc : B.card = b := by simp only [B,Nat.card_Icc,b]; omega
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro l hl hb
    have p := (mem_Icc.mp hl).2
    have q := (mem_Icc.mp hb).1
    omega
  have nb (l : ℕ) (hl : l ∈ B) : l ∉ A := fun h => disjoint_left.mp dis h hl
  have inj : Set.InjOn f (B : Set ℕ) := by
    intro x hx y hy eq
    have eq' : a*w x = a*w y := by simpa only [f,if_neg (nb x hx),if_neg (nb y hy)] using eq
    have hw := Nat.eq_of_mul_eq_mul_left (show 0 < a from Nat.succ_pos _) eq'
    have xlo := (mem_Icc.mp hx).1
    have ylo := (mem_Icc.mp hy).1
    have hp : Nat.nth Nat.Prime (x-1) = Nat.nth Nat.Prime (y-1) := Nat.add_right_cancel hw
    have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hp
    omega
  have scaled (l : ℕ) (_hl : l ∈ A ∪ B) : w l ∣ f l := by
    by_cases ha : l ∈ A <;> simp [f,ha]
  have bounds (l : ℕ) (hl : l ∈ A ∪ B) :
      b*w i ≤ f l ∧ f l ≤ b*w j ∨ a*w s ≤ f l ∧ f l ≤ a*w t := by
    rcases mem_union.mp hl with ha | hb
    · rw [show f l = b*w l by simp [f,ha]]
      exact Or.inl ⟨Nat.mul_le_mul_left _ (hmon (mem_Icc.mp ha).1),
        Nat.mul_le_mul_left _ (hmon (mem_Icc.mp ha).2)⟩
    · rw [show f l = a*w l by simp [f,nb l hb]]
      exact Or.inr ⟨Nat.mul_le_mul_left _ (hmon (mem_Icc.mp hb).1),
        Nat.mul_le_mul_left _ (hmon (mem_Icc.mp hb).2)⟩
  have span (k : ℕ) (hk : k ∈ B) (l : ℕ) (hl : l ∈ A ∪ B) : f k-f l+(f l-f k) ≤ W := by
    simpa only [W,Nat.mul_sub] using width_of_overlap
      (Nat.mul_le_mul_left b (hmon hij)) (Nat.mul_le_mul_left a (hmon hst)) h1 h2
      (bounds k (mem_union_right _ hk)) (bounds l hl)
  have hc : A.card < B.card := by rw [ac,bc]; dsimp [a,b]; omega
  obtain ⟨k,hk,hkW⟩ := pivot_bound hc inj scaled span rep
  have ec : (A ∪ B).card-1 = j-i+(t-s)+1 := by
    rw [card_union_of_disjoint dis,ac,bc]
    dsimp [a,b]
    omega
  rw [ec] at hkW
  have ws := (hmon (mem_Icc.mp hk).1).trans hkW
  by_cases h : b*(w j-w i) ≤ a*(w t-w s)
  · have le : W ≤ 2*(a*(w t-w s)) := by dsimp only [W]; omega
    exact left d i j s t hd hi hij hjs hst hlen h
      (ws.trans (Nat.pow_le_pow_left le _)) h1 h2 rep parity eqsum
  · have hh := lt_of_not_ge h
    have le : W ≤ 2*(b*(w j-w i)) := by dsimp only [W]; omega
    exact right d i j s t hd hi hij hjs hst hlen hh
      (ws.trans (Nat.pow_le_pow_left le _)) h1 h2 rep parity eqsum

end OMA.R_oeis_a006093_R2_H2_R2_H1_R1
