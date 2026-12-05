import OMAStatements.S_mo_297859
import Mathlib

open Finset OMA.S_mo_297859

namespace DistinctGroups

lemma sum_ind {n : ℕ} (G : Finset (Fin n)) :
    (∑ a : Fin n, if a ∈ G then 1 else 0) = G.card := by
  rw [← Finset.sum_filter]
  simp

lemma sum_mult {b n : ℕ} (G : Groups b n) :
    (∑ a, OMA.S_mo_297859.multiplicity G a) = ∑ j, (G j).card := by
  unfold OMA.S_mo_297859.multiplicity
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => sum_ind (G j))

theorem pack {n b k : ℕ} (c : Counts n) (hsize : ∑ a, c a ≤ b*k)
    (hmax : ∀ a, c a ≤ b) : fits c b k := by
  induction b generalizing c with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun j => j.elim0⟩
    funext a
    have hz := Nat.eq_zero_of_le_zero (hmax a)
    simp [OMA.S_mo_297859.multiplicity, hz]
  | succ b ih =>
    classical
    let P := Finset.univ.filter fun a => 0 < c a
    let S := Finset.univ.filter fun a => c a = b+1
    let s := ∑ a, c a
    have hS : S ⊆ P := by
      intro a ha
      have he : c a = b+1 := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hSsum : ∑ a ∈ S, c a = S.card * (b+1) :=
      Finset.sum_const_nat (fun a ha => (Finset.mem_filter.mp ha).2)
    have hPsum : ∑ a ∈ P, c a = s := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> omega
    have hScard : S.card ≤ k := by
      have hsle : (∑ a ∈ S, c a) ≤ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
      rw [hSsum] at hsle
      exact Nat.le_of_mul_le_mul_right (hsle.trans (by simpa [Nat.mul_comm] using hsize)) (by omega)
    have hPbound : s ≤ P.card*(b+1) := by
      rw [← hPsum]
      simpa using (Finset.sum_le_sum (s := P) (fun a _ => hmax a))
    have hneedk : s - b*k ≤ k := by
      have hs : s ≤ (b+1)*k := hsize
      rw [Nat.add_mul, one_mul] at hs
      omega
    have hneedP : s - b*k ≤ P.card := by
      by_cases hp : k ≤ P.card
      · exact hneedk.trans hp
      · have hm := Nat.mul_le_mul_left b (show P.card ≤ k by omega)
        rw [Nat.mul_add, mul_one, Nat.mul_comm P.card b] at hPbound
        omega
    let g := max S.card (s - b*k)
    obtain ⟨A, hSA, hAP, hA⟩ :=
      Finset.exists_subsuperset_card_eq hS (le_max_left S.card _) (max_le (Finset.card_le_card hS) hneedP)
    have hAk : A.card ≤ k := hA.trans_le (max_le hScard hneedk)
    let reduced := fun a => c a - if a ∈ A then 1 else 0
    have hadd (a : Fin n) : reduced a + (if a ∈ A then 1 else 0) = c a := by
      by_cases ha : a ∈ A
      · have hp := (Finset.mem_filter.mp (hAP ha)).2
        simp only [reduced, if_pos ha]
        omega
      · simp [reduced, ha]
    have hredMax (a : Fin n) : reduced a ≤ b := by
      have ha := hmax a
      by_cases hab : c a = b+1
      · have hmem : a ∈ A := hSA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
        simp [reduced, hmem, hab]
      · exact (Nat.sub_le _ _).trans (by omega)
    have htotal : (∑ a, reduced a) + A.card = s := by
      rw [← sum_ind A, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => hadd a)
    have hredSum : ∑ a, reduced a ≤ b*k := by
      have hh : s - b*k ≤ A.card := hA.symm ▸ le_max_right S.card (s - b*k)
      omega
    obtain ⟨G, hG, hGcard⟩ := ih reduced hredSum hredMax
    let groups : Groups (b+1) n := Fin.cons A G
    refine ⟨groups, ?_, ?_⟩
    · funext a
      unfold OMA.S_mo_297859.multiplicity
      dsimp only [groups]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change (if a ∈ A then 1 else 0) + OMA.S_mo_297859.multiplicity G a = c a
      rw [hG, Nat.add_comm]
      exact hadd a
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [groups] using hAk
      · simpa [groups] using hGcard i

theorem fits_iff {n b k : ℕ} (c : Counts n) :
    fits c b k ↔ (∑ a, c a) ≤ b*k ∧ ∀ a, c a ≤ b := by
  constructor
  · rintro ⟨G, rfl, hG⟩
    constructor
    · rw [sum_mult G]
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) (f := fun j => (G j).card)
        (g := fun _ => k) (fun j _ => hG j))
    · intro a
      change (∑ j : Fin b, if a ∈ G j then 1 else 0) ≤ b
      calc
        _ ≤ ∑ _ : Fin b, (1 : ℕ) := by
          exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = b := by simp
  · rintro ⟨hsize, hmax⟩
    exact pack c hsize hmax

lemma chooseCounts {n : ℕ} (c : Counts n) (N : ℕ) (h : N ≤ ∑ a, c a) :
    ∃ d : Counts n, (∀ a, d a ≤ c a) ∧ ∑ a, d a = N := by
  induction N generalizing c with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ N ih =>
    classical
    have ha : ∃ a, 0 < c a := by
      by_contra! hz
      have he : ∑ a, c a = 0 := Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hz a)
      omega
    obtain ⟨a, ha⟩ := ha
    let u (i : Fin n) : ℕ := if i ∈ ({a} : Finset (Fin n)) then 1 else 0
    let cut (i : Fin n) := c i - u i
    have huz : ∑ i, u i = 1 := by simpa only [Finset.card_singleton] using sum_ind {a}
    have hcut (i : Fin n) : cut i + u i = c i := by
      by_cases hi : i = a
      · subst i
        simp only [cut, u, Finset.mem_singleton_self, if_true]
        omega
      · simp [cut, u, hi]
    have ht : (∑ i, cut i) + 1 = ∑ i, c i := by
      rw [← huz, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hcut i)
    obtain ⟨d, hd, hdt⟩ := ih cut (by omega)
    refine ⟨fun i => d i + u i, fun i => (Nat.add_le_add_right (hd i) _).trans_eq (hcut i), ?_⟩
    rw [Finset.sum_add_distrib, hdt, huz]

lemma append_mult {b t n : ℕ} (G : Groups t n) (H : Groups b n) (a : Fin n) :
    OMA.S_mo_297859.multiplicity (Fin.addCases G H : Groups (t+b) n) a = OMA.S_mo_297859.multiplicity G a + OMA.S_mo_297859.multiplicity H a := by
  unfold OMA.S_mo_297859.multiplicity
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem complete_iff {n t k : ℕ} (c : Counts n) (hk : 0 < k) :
    completeFull c t k ↔ t*k ≤ ∑ a, min (c a) t := by
  constructor
  · rintro ⟨b, G, hG, hGcard, hfull⟩
    let front : Groups t n := fun j => G (j.castAdd b)
    let back : Groups b n := fun j => G (j.natAdd t)
    have hp (a : Fin n) : OMA.S_mo_297859.multiplicity front a + OMA.S_mo_297859.multiplicity back a = c a := by
      have eq := congrFun hG a
      simpa only [OMA.S_mo_297859.multiplicity, Fin.sum_univ_add, front, back] using eq
    have hfront : fits (OMA.S_mo_297859.multiplicity front) t k :=
      ⟨front, rfl, fun i => (hfull i).le⟩
    have hb := (fits_iff (OMA.S_mo_297859.multiplicity front)).mp hfront
    have htot : ∑ a, OMA.S_mo_297859.multiplicity front a = t*k := by
      rw [sum_mult front]
      calc
        (∑ j, (front j).card) = ∑ _ : Fin t, k :=
          Finset.sum_congr rfl (fun j _ => hfull j)
        _ = t*k := by simp
    calc
      t*k = ∑ a, OMA.S_mo_297859.multiplicity front a := htot.symm
      _ ≤ _ := Finset.sum_le_sum (fun a _ => le_min (by have h := hp a; omega) (hb.2 a))
  · intro h
    obtain ⟨d, hd, htot⟩ := chooseCounts (fun a => min (c a) t) (t*k) h
    obtain ⟨G, hG, hGcard⟩ := pack d htot.le (fun a => (hd a).trans (min_le_right _ _))
    have hfull (j : Fin t) : (G j).card = k := by
      have hsum : ∑ i, (G i).card = t*k := by
        rw [← sum_mult G, hG, htot]
      apply (hGcard j).antisymm
      by_contra! hn
      have hlt : (∑ i, (G i).card) < ∑ _ : Fin t, k := by
        exact Finset.sum_lt_sum (fun i _ => hGcard i) ⟨j, Finset.mem_univ _, hn⟩
      simpa [hsum] using hlt
    let r (a : Fin n) := c a - d a
    let b := ∑ a, r a
    have hb : (∑ a, r a) ≤ b*k := by
      change b ≤ b*k
      simpa using Nat.mul_le_mul_left b hk
    obtain ⟨H, hH, hHcard⟩ := pack r hb (fun a => Finset.single_le_sum
      (fun i _ => Nat.zero_le (r i)) (Finset.mem_univ a))
    refine ⟨b, Fin.addCases G H, ?_, ?_, ?_⟩
    · funext a
      change OMA.S_mo_297859.multiplicity (Fin.addCases G H : Groups (t+b) n) a = c a
      rw [append_mult, hG, hH]
      have hda := (hd a).trans (min_le_left (c a) t)
      simp only [r]
      omega
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using hGcard i
      · simpa using hHcard i
    · intro i
      simpa using hfull i

lemma small_iff {n b k : ℕ} (c : Counts n) (hk : 0 < k) :
    fits c b k ↔ smallFormula c k ≤ b := by
  rw [fits_iff, smallFormula, max_le_iff, Finset.sup_le_iff]
  have h : ((∑ a, c a)+k-1)/k ≤ b ↔ (∑ a, c a) ≤ b*k := by
    rw [Nat.div_le_iff_le_mul_add_pred hk, Nat.mul_comm k b]
    omega
  simp [h]

lemma minimum_eq {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    minimumGroups c k = smallFormula c k := by
  apply IsLeast.csInf_eq
  refine ⟨(small_iff c hk).mpr le_rfl, fun b hb => (small_iff c hk).mp hb⟩

lemma maximum_eq {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    maximumFull c k = fullFormula c k := by
  let S := Finset.range ((∑ a, c a)+1)
  let f (t : ℕ) := if t*k ≤ ∑ a, min (c a) t then t else 0
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  apply IsGreatest.csSup_eq
  constructor
  · change completeFull c (S.sup f) k
    obtain ⟨t, _, he⟩ := Finset.exists_mem_eq_sup S hS f
    rw [he]
    apply (complete_iff c hk).mpr
    by_cases ht : t*k ≤ ∑ a, min (c a) t
    · simpa only [f, if_pos ht] using ht
    · simp [f, if_neg ht]
  · intro t ht
    have h := (complete_iff c hk).mp ht
    have htS : t ∈ S := by
      apply Finset.mem_range.mpr
      have h₁ : t ≤ t*k := by simpa using Nat.mul_le_mul_left t hk
      have h₂ : (∑ a, min (c a) t) ≤ ∑ a, c a := Finset.sum_le_sum fun a _ => min_le_left _ _
      exact Nat.lt_succ_of_le (h₁.trans (h.trans h₂))
    change t ≤ S.sup f
    have hle : f t ≤ S.sup f := Finset.le_sup htS
    simpa only [f, if_pos h] using hle

def content {α : Type} [DecidableEq α] {L : ℕ} (w : Fin L → α) :
    α → Fin (L+1) :=
  fun a => ⟨(Finset.univ.filter fun j => w j = a).card, by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin L))) (fun j => w j = a)
    simpa using Nat.lt_succ_of_le h⟩

def profiles (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) :
    Finset (α → Fin (L+1)) :=
  Finset.univ.filter fun p => (∑ a, (p a : ℕ)) = L

section Fibers
open MvPolynomial

variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

theorem content_mem (w : Fin L → α) : content w ∈ profiles α L := by
  classical
  simpa [profiles, content] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin L)) (Finset.univ : Finset α) w)

theorem fiber_card (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
    (Finset.univ.filter (fun w : Fin L → α => content w = p)).card =
      Nat.multinomial Finset.univ (fun a => (p a : ℕ)) := by
  classical
  let expn (q : α → Fin (L + 1)) : α →₀ ℕ :=
    Finsupp.indicator Finset.univ (fun a _ => (q a : ℕ))
  have val (q : α → Fin (L + 1)) (a : α) : expn q a = (q a : ℕ) := by
    simp [expn, Finsupp.indicator_of_mem]
  have expeq (q : α → Fin (L + 1)) : expn p = expn q ↔ q = p := by
    constructor
    · intro h
      funext a
      apply Fin.ext
      simpa only [val] using (DFunLike.congr_fun h a).symm
    · rintro rfl
      rfl
  have hsum : (expn p).sum (fun _ m => m) = L := by
    rw [Finsupp.sum_of_support_subset (s := Finset.univ) _ (Finset.subset_univ _) _ (by simp)]
    simpa [profiles, val] using hp
  have hmulti : (expn p).multinomial =
      Nat.multinomial Finset.univ (fun a => (p a : ℕ)) := by
    calc
      _ = Nat.multinomial Finset.univ (expn p) :=
        (Finsupp.multinomial_of_support_subset (d := expn p) (Finset.subset_univ _)).symm
      _ = _ := congrArg (Nat.multinomial Finset.univ) (funext (val p))
  have product (w : Fin L → α) :
      (∏ i, X (w i) : MvPolynomial α ℕ) = ∏ a, (X a) ^ (content w a : ℕ) := by
    rw [← Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset α)) (g := w) (fun _ _ => Finset.mem_univ _) X]
    simp [content]
  have hcoeff (w : Fin L → α) :
      coeff (expn p) (∏ i, X (w i) : MvPolynomial α ℕ) =
        if content w = p then 1 else 0 := by
    rw [product, coeff_prod_X_pow]
    by_cases hw : content w = p
    · have hd : expn p = Finsupp.indicator Finset.univ (fun a _ => (content w a : ℕ)) :=
        (expeq _).mpr hw
      simp [hd, hw]
    · have hd : expn p ≠ Finsupp.indicator Finset.univ (fun a _ => (content w a : ℕ)) :=
        fun h => hw ((expeq _).mp h)
      simp [hd, hw]
  calc
    _ = ∑ w : Fin L → α, if content w = p then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = coeff (expn p) ((∑ a, X a : MvPolynomial α ℕ) ^ L) := by
      rw [Fintype.sum_pow, coeff_sum]
      simp_rw [hcoeff]
    _ = _ := by simp [coeff_sum_X_pow_of_fintype, hsum, hmulti]


end Fibers

lemma content_occ {m n : ℕ} (w : Fin m → Fin n) :
    occupied w = fun a => (content w a : ℕ) := by
  funext a
  have h := sum_ind (Finset.univ.filter fun i => w i = a)
  simpa [occupied, content] using h

lemma expectation_eq {m n : ℕ} (f : Counts n → ℕ) :
    expectation m n f = occupancyAverage m n f := by
  classical
  unfold expectation occupancyAverage
  congr 1
  rw [← Finset.sum_filter]
  change (∑ w : Fin m → Fin n, (f (occupied w) : ℚ)) =
    ∑ p ∈ profiles (Fin n) m,
      (Nat.multinomial Finset.univ (fun a => (p a : ℕ)) : ℚ) * ↑(f (fun a => (p a : ℕ)))
  have maps : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin n)), content w ∈ profiles (Fin n) m :=
    fun w _ => content_mem w
  simp_rw [content_occ]
  rw [← Finset.sum_fiberwise_of_maps_to' maps (fun p => (f (fun a => (p a : ℕ)) : ℚ))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_const, nsmul_eq_mul, fiber_card p hp]

end DistinctGroups

theorem OMA.solution : type_of% @OMA.S_mo_297859.main := by
  open DistinctGroups in
  refine ⟨fun c => fits_iff c, fun c hk => complete_iff c hk, ?_, ?_⟩
  · intro n k c hk
    exact ⟨minimum_eq c hk, maximum_eq c hk⟩
  · intro m n k hn hk
    constructor
    · simpa only [minimum_eq _ hk] using
        (expectation_eq (m := m) (n := n) (fun c => smallFormula c k))
    · simpa only [maximum_eq _ hk] using
        (expectation_eq (m := m) (n := n) (fun c => fullFormula c k))