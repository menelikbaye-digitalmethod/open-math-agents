import OMAStatements.S_oeis_a319882

/-!
Changing the order of an even-sized square fiber preserves inversion parity.
For p ≡ 3 mod 4, the folded fourth-power permutation has positive sign.
Unfolding adds one inversion for every later index of a nonresidue, modulo
two. The resulting count of even nonresidues is evaluated by splitting the
quadratic excess into even and odd residues. Only the class-number
identification of the excess is needed in the p ≡ 7 mod 8 case.
-/

open Finset Equiv Function
open OMA.S_oeis_a319882 (t h)

namespace OMA.R_oeis_a319882_R1

private def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

private theorem rep_le (a p : ℕ) (hp : p % 2 = 1) : R a p ≤ (p - 1) / 2 := by
  unfold R
  have hm := Nat.mod_lt a (show 0 < p by omega)
  omega

private theorem rep_sign (a p : ℕ) [Fact p.Prime] :
    (R a p : ZMod p) = (a : ZMod p) ∨ (R a p : ZMod p) = -(a : ZMod p) := by
  have hm : ((a % p : ℕ) : ZMod p) = a := (ZMod.natCast_mod a p)
  unfold R
  by_cases h : a % p ≤ p - a % p
  · exact Or.inl (by rw [min_eq_left h, hm])
  · right
    rw [min_eq_right (by omega : p - a % p ≤ a % p),
      Nat.cast_sub ((Nat.mod_lt a (Fact.out : p.Prime).pos).le), ZMod.natCast_self, hm, zero_sub]

private theorem reps_unique {p a b : ℕ} (hp : 0 < p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2)
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p)) : a = b := by
  rcases h with h | h
  · simpa [ZMod.val_natCast_of_lt (show a < p by omega),
      ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val h
  · have hz : ((a + b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    by_contra hne
    have hsum : 0 < a + b := by omega
    have := Nat.le_of_dvd hsum hd
    omega

private theorem rep_pos {p a : ℕ} [Fact p.Prime] (h : (a : ZMod p) ≠ 0) : 0 < R a p := by
  by_contra! hn
  have hz : R a p = 0 := by omega
  rcases rep_sign a p with h' | h'
  · exact h (by simpa [hz] using h'.symm)
  · exact h (by simpa [hz] using h'.symm)

private theorem fin_cast_ne_zero {p : ℕ} (hp : 0 < p) (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (Nat.succ_pos i.val) hd
  omega

private theorem odd_of_fin {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) : p % 2 = 1 := by
  have hi := i.isLt
  rcases (Fact.out : p.Prime).eq_two_or_odd with he | ho
  · omega
  · exact ho

private def squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    Fin ((p - 1) / 2) :=
  ⟨R ((i.val + 1) ^ 2) p - 1, by
    have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
    have hle := rep_le ((i.val + 1) ^ 2) p (odd_of_fin i)
    omega⟩

private theorem succ_squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep i).val + 1 = R ((i.val + 1) ^ 2) p := by
  have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
  change _ - 1 + 1 = _
  omega

private theorem squareRep_injective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Injective (squareRep (p := p)) := by
  intro i j hij
  have hrep : R ((i.val + 1) ^ 2) p = R ((j.val + 1) ^ 2) p := by
    rw [← succ_squareRep i, ← succ_squareRep j, hij]
  have hsign :
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = ((j.val + 1 : ℕ) : ZMod p) ^ 2 ∨
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = -(((j.val + 1 : ℕ) : ZMod p) ^ 2) := by
    rcases rep_sign ((i.val + 1) ^ 2) p with h | h <;>
      rcases rep_sign ((j.val + 1) ^ 2) p with k | k <;>
      rw [hrep] at h <;>
      simp only [Nat.cast_pow] at h k <;>
      first | exact Or.inl (h.symm.trans k) | exact Or.inr (h.symm.trans k)
            | exact Or.inl (neg_injective (h.symm.trans k))
            | exact Or.inr (neg_eq_iff_eq_neg.mp (h.symm.trans k))
  have hrep' : i.val + 1 = j.val + 1 := by
    apply reps_unique (Fact.out : p.Prime).pos (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)
    rcases hsign with h | h
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    · exfalso
      apply (ZMod.exists_sq_eq_neg_one_iff.not.mpr (not_not.mpr hp))
      have hj := fin_cast_ne_zero (Fact.out : p.Prime).pos j
      refine ⟨((i.val + 1 : ℕ) : ZMod p) / ((j.val + 1 : ℕ) : ZMod p), ?_⟩
      rw [← pow_two, div_pow, h, neg_div, div_self (pow_ne_zero _ hj)]
  exact Fin.ext (Nat.succ.inj hrep')

private theorem rep_square_square {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep (squareRep i)).val + 1 = R ((i.val + 1) ^ 4) p := by
  rw [succ_squareRep, succ_squareRep]
  apply reps_unique (Fact.out : p.Prime).pos (rep_le _ _ (odd_of_fin i)) (rep_le _ _ (odd_of_fin i))
  have h := rep_sign (R ((i.val + 1) ^ 2) p ^ 2) p
  have k := rep_sign ((i.val + 1) ^ 4) p
  have hk : ((R ((i.val + 1) ^ 2) p ^ 2 : ℕ) : ZMod p) =
      ((((i.val + 1) ^ 4 : ℕ)) : ZMod p) := by
    rw [Nat.cast_pow]
    rcases rep_sign ((i.val + 1) ^ 2) p with u | u <;>
      rw [u, Nat.cast_pow, Nat.cast_pow] <;> ring
  rw [hk] at h
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k.symm)
  · exact Or.inr (h.trans (by simpa using congrArg Neg.neg k.symm))
  · exact Or.inr (h.trans (congrArg Neg.neg k.symm))
  · exact Or.inl (h.trans k.symm)

private def invPairs (I : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ I).filter (fun xy => xy.1 < xy.2 ∧ f xy.2 < f xy.1)

private def tiedInversions (I : Finset ℕ) (f g : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (invPairs I f).filter (fun xy => g xy.1 = g xy.2)

/-- Changing the order of whole fibers of an invariant involution changes the
inversion count by an even number. Inversions that become ties are counted separately. -/
private theorem inversion_parity (I : Finset ℕ) (f g τ : ℕ → ℕ)
    (hτmem : ∀ x ∈ I, τ x ∈ I) (hττ : ∀ x ∈ I, τ (τ x) = x)
    (hτne : ∀ x ∈ I, τ x ≠ x) (hfτ : ∀ x ∈ I, f (τ x) = f x)
    (hgτ : ∀ x ∈ I, g (τ x) = g x)
    (hfg : ∀ x y, f x = f y → g x = g y) :
    (invPairs I f).card % 2 = ((invPairs I g).card + (tiedInversions I f g).card) % 2 := by
  let A := invPairs I f
  let B := invPairs I g
  let C := tiedInversions I f g
  let A' := A \ C
  let D := (I ×ˢ I).filter (fun xy => f xy.1 < f xy.2 ∧ g xy.2 < g xy.1)
  let E := (A' \ B) ∪ (B \ A')
  have hA : A'.card + C.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hE : E.card + 2 * (A' ∩ B).card = A'.card + B.card := by
    have hdisj : Disjoint (A' \ B) (B \ A') := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_sdiff]
      tauto
    dsimp [E]
    rw [Finset.card_union_of_disjoint hdisj]
    have hleft := Finset.card_sdiff_add_card_inter A' B
    have hright := Finset.card_sdiff_add_card_inter B A'
    rw [Finset.inter_comm B A'] at hright
    omega
  have memE (x y : ℕ) : (x, y) ∈ E ↔ x ∈ I ∧ y ∈ I ∧ x < y ∧
      ((f x < f y ∧ g y < g x) ∨ (f y < f x ∧ g x < g y)) := by
    dsimp [E, A', A, B, C, invPairs, tiedInversions]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product]
    have h := hfg x y
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> (simp [hx, hy] <;> omega)
  let sortIndex (xy : ℕ × ℕ) : ℕ × ℕ := if xy.1 < xy.2 then xy else xy.swap
  let sortValue (xy : ℕ × ℕ) : ℕ × ℕ := if f xy.1 < f xy.2 then xy else xy.swap
  have hDE : D.card = E.card := by
    apply Finset.card_nbij' sortIndex sortValue
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_product] at h
      have hne : x ≠ y := fun he => h.2.1.ne (congrArg f he)
      by_cases hxy : x < y
      · simp only [sortIndex, if_pos hxy, Finset.mem_coe, memE]
        exact ⟨h.1.1, h.1.2, hxy, Or.inl h.2⟩
      · simp only [sortIndex, if_neg hxy, Prod.swap, Finset.mem_coe, memE]
        exact ⟨h.1.2, h.1.1, lt_of_le_of_ne (Nat.le_of_not_gt hxy) hne.symm, Or.inr h.2⟩
    · rintro ⟨x, y⟩ h
      rw [Finset.mem_coe, memE] at h
      rcases h with ⟨hx, hy, _, hxy | hyx⟩
      · simpa [sortValue, hxy.1, D] using And.intro (And.intro hx hy) hxy
      · have hn := hyx.1.not_gt
        simpa [sortValue, hn, D, Prod.swap] using And.intro (And.intro hy hx) hyx
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_product] at h
      by_cases hxy : x < y
      · simp [sortValue, sortIndex, hxy, h.2.1]
      · simp [sortValue, sortIndex, hxy, h.2.1.not_gt, Prod.swap]
    · rintro ⟨x, y⟩ h
      rw [Finset.mem_coe, memE] at h
      rcases h with ⟨_, _, hxy, h | h⟩
      · simp [sortIndex, sortValue, hxy, h.1]
      · simp [sortIndex, sortValue, hxy.not_gt, h.1.not_gt, Prod.swap]
  let toggle (xy : ℕ × ℕ) : ℕ × ℕ := (τ xy.1, xy.2)
  have toggle_mem {xy : ℕ × ℕ} (h : xy ∈ D) : toggle xy ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨hτmem _ h.1.1, h.1.2⟩, by simpa [toggle, hfτ _ h.1.1, hgτ _ h.1.1] using h.2⟩
  have first_mem {xy : ℕ × ℕ} (h : xy ∈ D) : xy.1 ∈ I :=
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  let key (xy : ℕ × ℕ) := xy.1 < τ xy.1
  have htog {xy : ℕ × ℕ} (h : xy ∈ D) : toggle (toggle xy) = xy := by
    simp [toggle, hττ _ (first_mem h)]
  have hflip {xy : ℕ × ℕ} (h : xy ∈ D) : key (toggle xy) ↔ ¬ key xy := by
    have hi := first_mem h
    have hne := hτne _ hi
    simp only [key, toggle, hττ _ hi]
    omega
  have hD : (D.filter key).card = (D.filter fun xy => ¬ key xy).card := by
    apply Finset.card_nbij' toggle toggle
    · intro xy h
      have h' := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨toggle_mem h'.1, fun hcontra => (hflip h'.1).mp hcontra h'.2⟩)
    · intro xy h
      have h' := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨toggle_mem h'.1, (hflip h'.1).mpr h'.2⟩)
    · intro xy h
      exact htog (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
    · intro xy h
      exact htog (Finset.mem_filter.mp (Finset.mem_coe.mp h)).1
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) key
  change A.card % 2 = (B.card + C.card) % 2
  omega

private theorem same_rep_iff {p a b : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p) := by
  have ha := rep_sign a p
  have hb := rep_sign b p
  constructor
  · intro h
    rw [h] at ha
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.symm.trans hb)
    · exact Or.inr (ha.symm.trans hb)
    · exact Or.inr (neg_eq_iff_eq_neg.mp (ha.symm.trans hb))
    · exact Or.inl (neg_injective (ha.symm.trans hb))
  · intro h
    refine reps_unique (Fact.out : p.Prime).pos (rep_le a p hp) (rep_le b p hp) ?_
    rcases h with h | h <;> rw [h] at ha <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (try simp only [neg_neg] at ha) <;>
      first | exact Or.inl (ha.trans hb.symm) | exact Or.inr (ha.trans (congrArg Neg.neg hb.symm))
            | exact Or.inr (ha.trans (by simpa using congrArg Neg.neg hb.symm))

private def indices (p : ℕ) : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)

private def squared (p x : ℕ) : ℕ := R (x ^ 2) p

private def fourth (p x : ℕ) : ℕ := R (x ^ 4) p

private theorem cast_ne_zero_of_mem {p x : ℕ} (hx : x ∈ indices p) : (x : ZMod p) ≠ 0 := by
  intro hz
  simp only [indices, Finset.mem_Icc] at hx
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (show 0 < x by omega) hd
  omega

/-- For primes congruent to 1 mod 4, square-residue fibers can be paired. -/
private theorem reorder_square_fibers {p : ℕ} (hprime : p.Prime) (hp : p % 4 = 1) (G : ℕ → ℕ)
    (hG : ∀ x y, squared p x = squared p y → G x = G y) :
    (invPairs (indices p) (squared p)).card % 2 =
      ((invPairs (indices p) G).card + (tiedInversions (indices p) (squared p) G).card) % 2 := by
  let : Fact p.Prime := ⟨hprime⟩
  have ho : p % 2 = 1 := by omega
  obtain ⟨s, hs'⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  have hs : s ^ 2 = -1 := by rw [sq, ← hs']
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hn : (1 : ZMod p) ≠ -1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := congrArg (1 + ·) h
        _ = 0 := by simp
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hprime.two_le
    omega
  let τ (x : ℕ) : ℕ := R (s.val * x) p
  have hτcast (x : ℕ) : (τ x : ZMod p) = s * x ∨ (τ x : ZMod p) = -(s * x) := by
    simpa only [τ, Nat.cast_mul, ZMod.natCast_zmod_val] using rep_sign (s.val * x) p
  have hτmem (x : ℕ) (hx : x ∈ indices p) : τ x ∈ indices p := by
    have hz : ((s.val * x : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact mul_ne_zero hs0 (cast_ne_zero_of_mem hx)
    have hl := rep_pos hz
    exact Finset.mem_Icc.mpr ⟨hl, rep_le _ _ ho⟩
  have hτinv (x : ℕ) (hx : x ∈ indices p) : τ (τ x) = x := by
    refine reps_unique hprime.pos (Finset.mem_Icc.mp (hτmem _ (hτmem _ hx))).2
      (Finset.mem_Icc.mp hx).2 ?_
    rcases hτcast x with h | h <;>
      rcases hτcast (τ x) with k | k <;>
      simp only [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg] at k <;>
      first | exact Or.inl k | exact Or.inr k
  have hτne (x : ℕ) (hx : x ∈ indices p) : τ x ≠ x := by
    intro h
    have nz := cast_ne_zero_of_mem hx
    have hc := hτcast x
    rw [h] at hc
    have hs1 : s = 1 ∨ s = -1 := by
      rcases hc with hc | hc
      · exact Or.inl (mul_right_cancel₀ nz (by simpa only [one_mul] using hc.symm))
      · have hneg : s * (x : ZMod p) = -(x : ZMod p) := neg_eq_iff_eq_neg.mp hc.symm
        exact Or.inr (mul_right_cancel₀ nz (by simpa only [neg_mul, one_mul] using hneg))
    rcases hs1 with hs1 | hs1 <;> simp only [hs1, one_pow, neg_one_sq] at hs <;> exact hn hs
  have hfτ (x : ℕ) (_ : x ∈ indices p) : squared p (τ x) = squared p x := by
    simp only [squared, same_rep_iff ho, Nat.cast_pow]
    right
    rcases hτcast x with h | h <;> simp only [h, neg_sq, mul_pow, hs, neg_one_mul]
  exact inversion_parity (indices p) (squared p) G τ hτmem hτinv hτne hfτ
    (fun x hx => hG _ _ (hfτ x hx)) hG

private def rawFourth (p x : ℕ) : ℕ := x ^ 4 % p

private theorem fourth_as_square {K : Type*} [CommRing K] (x : K) : (x ^ 2) ^ 2 = x ^ 4 := by ring

private theorem equal_fourth_fibers {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) (x y : ℕ) :
    squared p x = squared p y ↔ rawFourth p x = rawFourth p y := by
  rw [squared, squared, same_rep_iff hp, Nat.cast_pow, Nat.cast_pow]
  simp only [rawFourth, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ← fourth_as_square,
    sq_eq_sq_iff_eq_or_eq_neg]

private theorem case_one_parity {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    t p % 2 = (invPairs (indices p) (squared p)).card % 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : p % 2 = 1 := by omega
  have he := reorder_square_fibers hp h4 (rawFourth p) (fun x y => (equal_fourth_fibers ho x y).mp)
  have ht : tiedInversions (indices p) (squared p) (rawFourth p) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, heq⟩ := Finset.mem_filter.mp h
    exact (Finset.mem_filter.mp hxy).2.2.ne ((equal_fourth_fibers ho x y).mpr heq).symm
  rw [ht, Finset.card_empty, add_zero] at he
  exact he.symm

private def labelInv {m : ℕ} (L : Fin m → ℕ) : Finset (Σ _ : Fin m, Fin m) :=
  (Equiv.Perm.finPairsLT m).filter (fun a => L a.1 < L a.2)

private def labelSign {m : ℕ} (L : Fin m → ℕ) : ℤˣ :=
  ∏ a ∈ Equiv.Perm.finPairsLT m, if L a.1 < L a.2 then -1 else 1

private theorem labelSign_pow {m : ℕ} (L : Fin m → ℕ) :
    labelSign L = (-1 : ℤˣ) ^ (labelInv L).card := by
  simp [labelSign, labelInv, Finset.prod_ite]

private theorem labelSign_perm {m : ℕ} {L : Fin m → ℕ} (hL : Injective L) (e : Equiv.Perm (Fin m)) :
    labelSign (fun x => L (e x)) = labelSign L * Equiv.Perm.signAux e := by
  let s := Equiv.Perm.finPairsLT m
  calc
    (∏ a ∈ s, if L (e a.1) < L (e a.2) then (-1 : ℤˣ) else 1) =
        ∏ a ∈ s, (if L (Equiv.Perm.signBijAux e a).1 < L (Equiv.Perm.signBijAux e a).2 then -1 else 1) *
          (if e a.1 ≤ e a.2 then -1 else 1) := by
      apply Finset.prod_congr rfl
      rintro ⟨a, b⟩ hab
      have hab' := Equiv.Perm.mem_finPairsLT.mp hab
      have hne := e.injective.ne hab'.ne
      have hLne := hL.ne hne
      by_cases he : e b < e a
      · simp [Equiv.Perm.signBijAux, he, he.not_ge]
      · have h' : e a < e b := lt_of_le_of_ne (le_of_not_gt he) hne.symm
        rcases lt_or_gt_of_ne hLne with ht | ht <;>
          simp [Equiv.Perm.signBijAux, he, h'.le, ht, ht.not_gt]
    _ = labelSign L * Equiv.Perm.signAux e := by
      rw [Finset.prod_mul_distrib]
      congr 1
      unfold labelSign
      exact Finset.prod_nbij (Equiv.Perm.signBijAux e) Equiv.Perm.signBijAux_mem
        Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj (fun _ _ => rfl)

private theorem labelInv_indices {p : ℕ} (L : ℕ → ℕ) :
    (labelInv (fun i : Fin ((p - 1) / 2) => L (i.val + 1))).card = (invPairs (indices p) L).card := by
  let m := (p - 1) / 2
  refine Finset.card_nbij (fun a : Σ _ : Fin m, Fin m => (a.2.val + 1, a.1.val + 1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have h' : j < i ∧ L (i.val + 1) < L (j.val + 1) := by
      simpa [labelInv, Equiv.Perm.mem_finPairsLT] using h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, Nat.succ_le_of_lt j.isLt⟩, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩⟩,
      Nat.succ_lt_succ h'.1, h'.2⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    exact Sigma.ext (Fin.ext (by simpa using congrArg Prod.snd h))
      (heq_of_eq (Fin.ext (by simpa using congrArg Prod.fst h)))
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hij, hr⟩ := h
    let i' : Fin m := ⟨i - 1, by dsimp [m]; omega⟩
    let j' : Fin m := ⟨j - 1, by dsimp [m]; omega⟩
    have hi'' : i'.val + 1 = i := by dsimp [i']; omega
    have hj'' : j'.val + 1 = j := by dsimp [j']; omega
    refine ⟨⟨j', i'⟩, ?_, Prod.ext hi'' hj''⟩
    simp only [Finset.mem_coe, labelInv, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    exact ⟨by change i'.val < j'.val; omega, by simpa only [hi'', hj''] using hr⟩

private def chi (p x : ℕ) : ℤ := jacobiSym (x : ℤ) p

private theorem chi_field {p x : ℕ} [Fact p.Prime] :
    chi p x = quadraticChar (ZMod p) (x : ZMod p) := by
  simp [chi, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]

private theorem chi_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 :=
  (quadraticChar_neg_one_iff_not_isSquare).mpr (fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp)

private def unfoldValue (p x : ℕ) : ℕ := if chi p x = -1 then p - x else x

private theorem unfold_inv_iff {p a b : ℕ} (ha : a ∈ indices p) (hb : b ∈ indices p)
    (hab : a < b) : unfoldValue p b < unfoldValue p a ↔ chi p a = -1 := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  unfold unfoldValue
  split_ifs <;> omega

private theorem unfold_injective {p : ℕ} : Set.InjOn (unfoldValue p) (indices p : Set ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  unfold unfoldValue at h
  split_ifs at h <;> omega

private theorem raw_eq_unfold {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {x : ℕ}
    (hx : x ∈ indices p) : rawFourth p x = unfoldValue p (fourth p x) := by
  have hpp := (Fact.out : p.Prime).pos
  have ho : p % 2 = 1 := by omega
  let a := fourth p x
  let u := (x : ZMod p) ^ 4
  have hu : u ≠ 0 := pow_ne_zero _ (cast_ne_zero_of_mem hx)
  have hs : IsSquare u := by
    refine ⟨(x : ZMod p) ^ 2, ?_⟩
    change (x : ZMod p) ^ 4 = (x : ZMod p) ^ 2 * (x : ZMod p) ^ 2
    ring
  have hc : quadraticChar (ZMod p) u = 1 := (quadraticChar_one_iff_isSquare hu).mpr hs
  have hle := rep_le (x ^ 4) p ho
  change a ≤ (p - 1) / 2 at hle
  have hval : u.val = rawFourth p x := by
    change ((x : ZMod p) ^ 4).val = _
    rw [← Nat.cast_pow, ZMod.val_natCast]
    rfl
  have hsign := rep_sign (x ^ 4) p
  simp only [Nat.cast_pow] at hsign
  change (a : ZMod p) = u ∨ (a : ZMod p) = -u at hsign
  rcases hsign with h | h
  · have hchi : chi p a ≠ -1 := by rw [chi_field, h, hc]; norm_num
    rw [← hval, unfoldValue, if_neg hchi, ← h, ZMod.val_natCast_of_lt (by omega)]
  · have hchi : chi p a = -1 := by
      rw [chi_field, h, ← neg_one_mul, map_mul, chi_neg_one hp, hc, mul_one]
    have hcast : ((p - a : ℕ) : ZMod p) = u := by
      rw [Nat.cast_sub (show a ≤ p by omega), ZMod.natCast_self, zero_sub, h, neg_neg]
    have hap : a ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      exact hu (by simpa using h.symm)
    rw [← hval, unfoldValue, if_pos hchi, ← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem raw_fourth_parity {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    t p % 2 = (invPairs (indices p) (unfoldValue p)).card % 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := (p - 1) / 2
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective squareRep
    (Finite.injective_iff_bijective.mp (squareRep_injective h4))
  let L (i : Fin m) := unfoldValue p (i.val + 1)
  have hmem (i : Fin m) : i.val + 1 ∈ indices p :=
    Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩
  have hinj : Injective L := by
    intro i j h
    have hv := unfold_injective (Finset.mem_coe.mpr (hmem i)) (Finset.mem_coe.mpr (hmem j)) h
    exact Fin.ext (Nat.succ.inj hv)
  have he (i : Fin m) : L ((e * e) i) = rawFourth p (i.val + 1) := by
    have hv : ((e * e) i).val + 1 = fourth p (i.val + 1) := rep_square_square i
    change unfoldValue p (((e * e) i).val + 1) = _
    rw [hv, ← raw_eq_unfold h4 (hmem i)]
  have hs := labelSign_perm hinj (e * e)
  rw [Equiv.Perm.signAux_mul, Int.units_mul_self, mul_one] at hs
  rw [show (fun x => L ((e * e) x)) = (fun i : Fin m => rawFourth p (i.val + 1)) from funext he,
    labelSign_pow, labelSign_pow, labelInv_indices, labelInv_indices] at hs
  change (-1 : ℤˣ) ^ t p = (-1) ^ (invPairs (indices p) (unfoldValue p)).card at hs
  rw [Int.units_pow_eq_pow_mod_two (-1) (t p),
    Int.units_pow_eq_pow_mod_two (-1) (invPairs (indices p) (unfoldValue p)).card] at hs
  rcases (show t p % 2 = 0 ∨ t p % 2 = 1 by omega) with h | h <;>
    rcases (show (invPairs (indices p) (unfoldValue p)).card % 2 = 0 ∨
      (invPairs (indices p) (unfoldValue p)).card % 2 = 1 by omega) with h' | h' <;>
    first | omega | norm_num [h, h'] at hs

private def evenNonresidues (p : ℕ) : Finset ℕ :=
  (indices p).filter (fun x => x % 2 = 0 ∧ chi p x = -1)

private theorem unfolded_count {p : ℕ} (hp : p % 4 = 3) :
    (invPairs (indices p) (unfoldValue p)).card % 2 = (evenNonresidues p).card % 2 := by
  let I := indices p
  let N := I.filter fun x => chi p x = -1
  let P := invPairs I (unfoldValue p)
  have hsem (x y : ℕ) : (x, y) ∈ P ↔ x ∈ N ∧ y ∈ I ∧ x < y := by
    simp only [P, invPairs, N, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hv⟩
      exact ⟨⟨hx, (unfold_inv_iff hx hy hxy).mp hv⟩, hy, hxy⟩
    · rintro ⟨⟨hx, hn⟩, hy, hxy⟩
      exact ⟨⟨hx, hy⟩, hxy, (unfold_inv_iff hx hy hxy).mpr hn⟩
  have hmaps : ∀ xy ∈ P, xy.1 ∈ N := by
    rintro ⟨x, y⟩ h
    exact ((hsem x y).mp h).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber (x : ℕ) (hx : x ∈ N) : (P.filter (fun xy => xy.1 = x)).card = (p - 1) / 2 - x := by
    have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
    rw [← show (Finset.Ioc x ((p - 1) / 2)).card = (p - 1) / 2 - x by simp]
    apply Finset.card_nbij' Prod.snd (fun y => (x, y))
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hab ⊢
      obtain ⟨⟨_, hb, hlt⟩, rfl⟩ := hab
      exact ⟨hlt, (Finset.mem_Icc.mp hb).2⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hy ⊢
      exact ⟨⟨hx, Finset.mem_Icc.mpr ⟨by omega, hy.2⟩, hy.1⟩, True.intro⟩
    · rintro ⟨a, b⟩ h
      exact Prod.ext (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2.symm rfl
    · intro y _; rfl
  change P.card % 2 = _
  rw [show P.card = (∑ x ∈ N, ((p - 1) / 2 - x)) from hsum.trans (Finset.sum_congr rfl hfiber)]
  rw [Finset.sum_nat_mod]
  have hs : (∑ x ∈ N, (((p - 1) / 2 - x) % 2)) = (evenNonresidues p).card := by
    have he : evenNonresidues p = N.filter (fun x => x % 2 = 0) := by
      ext x
      simp only [evenNonresidues, N, I, Finset.mem_filter]
      tauto
    calc
      _ = ∑ x ∈ N, (if x % 2 = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
        split_ifs <;> omega
      _ = _ := by rw [he, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp
  rw [hs]

private def low (p : ℕ) : Finset ℕ := Icc 1 (((p - 1) / 2) / 2)

private def high (p : ℕ) : Finset ℕ := Ioc (((p - 1) / 2) / 2) ((p - 1) / 2)

private def evens (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 = 0)

private def odds (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 ≠ 0)

private theorem double_maps (p : ℕ) : Set.BijOn (fun x : ℕ => 2 * x)
    (low p : Set ℕ) (evens p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, low, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ y _ h
    change 2 * x = 2 * y at h
    omega
  · intro x hx
    simp only [Finset.mem_coe, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨x / 2, ?_, by change 2 * (x / 2) = x; omega⟩
    simp only [Finset.mem_coe, low, Finset.mem_Icc]
    omega

private theorem reflect_double_maps {p : ℕ} (hp : p % 4 = 3) :
    Set.BijOn (fun x : ℕ => p - 2 * x) (high p : Set ℕ) (odds p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, high, odds, indices, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
    omega
  · intro x hx y hy he
    change p - 2 * x = p - 2 * y at he
    simp only [Finset.mem_coe, high, Finset.mem_Ioc] at hx hy
    omega
  · intro x hx
    simp only [Finset.mem_coe, odds, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨(p - x) / 2, ?_, by change p - 2 * ((p - x) / 2) = x; omega⟩
    simp only [Finset.mem_coe, high, Finset.mem_Ioc]
    omega

private theorem sum_chi_evens {p : ℕ} [Fact p.Prime] :
    ∑ x ∈ evens p, chi p x = chi p 2 * ∑ x ∈ low p, chi p x := by
  rw [Finset.mul_sum]
  symm
  have hb := double_maps p
  apply Finset.sum_nbij (fun x => 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  simp [chi_field, Nat.cast_mul, map_mul]

private theorem sum_chi_odds {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x ∈ odds p, chi p x = -(chi p 2 * ∑ x ∈ high p, chi p x) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  symm
  have hb := reflect_double_maps hp
  apply Finset.sum_nbij (fun x => p - 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  have hx' := Finset.mem_Ioc.mp hx
  simp only [chi_field, Nat.cast_sub (show 2 * x ≤ p by omega), Nat.cast_mul, ZMod.natCast_self, zero_sub]
  conv_rhs => rw [← neg_one_mul, map_mul, chi_neg_one hp, map_mul, neg_one_mul]

private theorem sum_half_partition (p : ℕ) :
    (∑ x ∈ indices p, chi p x) = (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) := by
  have hsplit : low p ∪ high p = indices p := by
    ext x
    simp only [Finset.mem_union, low, high, indices, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (low p) (high p) := by
    rw [Finset.disjoint_left]
    simp only [low, high, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]

private theorem excess_relation {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) =
      chi p 2 * (∑ x ∈ low p, chi p x) - chi p 2 * (∑ x ∈ high p, chi p x) := by
  rw [← sum_half_partition]
  have hh := Finset.sum_filter_add_sum_filter_not (s := indices p) (fun x : ℕ => x % 2 = 0) (chi p)
  change (∑ x ∈ evens p, chi p x) + (∑ x ∈ odds p, chi p x) = _ at hh
  rw [← hh, sum_chi_evens, sum_chi_odds hp, sub_eq_add_neg]

private theorem nonresidue_count {p : ℕ} [Fact p.Prime] :
    2 * ((evenNonresidues p).card : ℤ) =
      (((p - 1) / 2 / 2 : ℕ) : ℤ) - chi p 2 * (∑ x ∈ low p, chi p x) := by
  have hsum : (∑ x ∈ evens p, chi p x) = ((evens p).card : ℤ) - 2 * ((evenNonresidues p).card : ℤ) := by
    have hsign (x : ℕ) (hx : x ∈ evens p) :
        chi p x = 1 - 2 * (if chi p x = -1 then 1 else 0) := by
      have hx' : x ∈ indices p := Finset.mem_of_mem_filter _ hx
      have hz := cast_ne_zero_of_mem hx'
      have hc := quadraticChar_dichotomy hz
      rw [← chi_field] at hc
      rcases hc with h | h <;> norm_num [h]
    rw [Finset.sum_congr rfl hsign, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he : (evens p).filter (fun x => chi p x = -1) = evenNonresidues p := by
      ext x
      simp [evens, evenNonresidues, and_assoc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, he]
    simp
  have hb := double_maps p
  have hcard := Finset.card_nbij _ hb.mapsTo hb.injOn hb.surjOn
  change (low p).card = (evens p).card at hcard
  rw [show (low p).card = (p - 1) / 2 / 2 by simp [low, Nat.card_Icc]] at hcard
  rw [sum_chi_evens, ← hcard] at hsum
  omega

private theorem chi_two_cases {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (p % 8 = 3 → chi p 2 = -1) ∧ (p % 8 = 7 → chi p 2 = 1) := by
  have hp2 : p ≠ 2 := by omega
  rw [chi_field]
  have hcast : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (Fact.out : p.Prime).two_le
    omega
  change (_ → quadraticChar (ZMod p) (2 : ZMod p) = _) ∧ _
  constructor
  · intro h
    apply (quadraticChar_neg_one_iff_not_isSquare).mpr
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  · intro h
    apply (quadraticChar_one_iff_isSquare hcast).mpr
    exact (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h)

/-- Absolute-square inversion parity for p ≡ 1 mod 4. This is the corresponding
case of the merged A319480 proof, PR #83871. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (invPairs (indices p) (squared p)).card % 2 = ((p + 1) / 8) % 2

/-- Dirichlet's quadratic-excess class-number identity for p ≡ 7 mod 8,
with the class number expressed by the reduced-form enumeration in the statement. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 7 → (∑ x ∈ indices p, chi p x) = (h p : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319882.main := by
  intro h1 h2 p hp h2p
  let : Fact p.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2p)
  constructor
  · intro hn
    by_cases h4 : p % 4 = 1
    · rw [case_one_parity hp h4, h1 p hp h4]
      have : p % 8 = 1 ∨ p % 8 = 5 := by omega
      omega
    · have h4' : p % 4 = 3 := by omega
      have h3 : p % 8 = 3 := by omega
      have hc := (chi_two_cases h4').1 h3
      have he := excess_relation h4'
      rw [hc, neg_one_mul, neg_one_mul] at he
      have hlow : ∑ x ∈ low p, chi p x = 0 := by omega
      have hcount := nonresidue_count (p := p)
      rw [hlow, mul_zero, sub_zero] at hcount
      rw [raw_fourth_parity hp h4', unfolded_count h4']
      omega
  · intro h7
    have h4 : p % 4 = 3 := by omega
    have hc := (chi_two_cases h4).2 h7
    have he := excess_relation h4
    rw [hc, one_mul, one_mul] at he
    have hhigh : ∑ x ∈ high p, chi p x = 0 := by omega
    have hlow := h2 p hp h7
    rw [sum_half_partition, hhigh, add_zero] at hlow
    have hcount := nonresidue_count (p := p)
    rw [hc, one_mul, hlow] at hcount
    rw [raw_fourth_parity hp h4, unfolded_count h4]
    omega

end OMA.R_oeis_a319882_R1
