import OMAStatements.S_arxiv_1905_10319
import Mathlib

-- Lemma 5.1 of arXiv:1905.10319. A decomposition of the indicator of [i, i+n+1] into positive roots
-- has exactly one root containing the last simple root. Either that root is the simple root itself
-- (remove it) or it is longer (shorten it by one). This gives the Pascal recursion for the number of
-- decompositions with a given number of parts, hence the count C(n, k-1).

namespace OMA.Proof_arxiv_1905_10319

open OMA.S_arxiv_1905_10319

/-- The indicator of the interval [a, b], in simple root coordinates. -/
def I (r a b : ℕ) : Fin r → ℕ := fun t => if a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b then 1 else 0

/-- Decompositions of the indicator of [i, i+n] into exactly k positive roots. -/
def S (r i n k : ℕ) : Set (Multiset (Fin r → ℕ)) :=
  {s | (∀ x ∈ s, IsPositiveRoot r x) ∧ s.sum = I r i (i + n) ∧ Multiset.card s = k}

/-- Lengthen by e the roots that contain position q. -/
def β {r : ℕ} (q : Fin r) (e : Fin r → ℕ) (x : Fin r → ℕ) : Fin r → ℕ :=
  if x q = 0 then x else x + e

theorem posI (r a b : ℕ) (hab : a ≤ b) (hb : b < r) : IsPositiveRoot r (I r a b) := by
  left
  refine ⟨⟨a, by omega⟩, ⟨b, hb⟩, by simpa using hab, ?_⟩
  funext t
  simp [I, Fin.le_def]

theorem I_succ (r a m : ℕ) (h : a ≤ m) : I r a (m + 1) = I r a m + I r (m + 1) (m + 1) := by
  funext t
  simp only [I, Pi.add_apply]
  split_ifs <;> omega

theorem H1 (r i m : ℕ) (x : Fin r → ℕ) (hx : IsPositiveRoot r x) (hle : x ≤ I r i m) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ m ∧ b < r ∧ x = I r a b := by
  rcases hx with ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩
  · have ha := hle a
    have hb := hle b
    simp only [I, le_refl, hab, and_true, if_true] at ha hb
    split_ifs at ha with h1
    · split_ifs at hb with h2
      · refine ⟨a, b, h1.1, hab, h2.2, b.2, ?_⟩
        funext t
        simp only [I, Fin.le_def]
      · omega
    · omega
  · have hb := hle b
    simp only [I, le_refl, if_true] at hb
    split_ifs at hb <;> omega

theorem le_of_mem (r : ℕ) (s : Multiset (Fin r → ℕ)) (x : Fin r → ℕ) (hx : x ∈ s) : x ≤ s.sum :=
  Multiset.single_le_sum (fun _ _ => by simp) x hx

theorem L (r : ℕ) (s : Multiset (Fin r → ℕ)) (q : Fin r) (h : s.sum q = 1) :
    ∃ x0 s', s = x0 ::ₘ s' ∧ x0 q = 1 ∧ ∀ y ∈ s', y q = 0 := by
  have hx : ∃ x ∈ s, x q ≠ 0 := by
    by_contra hcon0
    have hcon : ∀ x ∈ s, x q = 0 := fun x hx => by
      by_contra h
      exact hcon0 ⟨x, hx, h⟩
    have h1 : s.sum q = 0 := by
      have := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin r => ℕ) q) s
      simp only [Pi.evalAddMonoidHom_apply] at this
      rw [this]
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact hcon x hx
    omega
  obtain ⟨x0, hx0, hne⟩ := hx
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx0
  rw [Multiset.sum_cons, Pi.add_apply] at h
  refine ⟨x0, s', rfl, by omega, fun y hy => ?_⟩
  have : y q ≤ s'.sum q := le_of_mem r s' y hy q
  omega

theorem S_zero (r i n : ℕ) (h : i + n < r) : S r i n 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨-, hsum, hcard⟩ := hs
  rw [Multiset.card_eq_zero] at hcard
  subst hcard
  have := congrFun hsum ⟨i, by omega⟩
  simp [I] at this

theorem step (r i n : ℕ) (q p : Fin r) (hq : (q : ℕ) = i + n) (hp : (p : ℕ) = i + n + 1)
    (k : ℕ) :
    S r i (n + 1) (k + 1) =
      (fun s => I r (i + n + 1) (i + n + 1) ::ₘ s) '' S r i n k ∪
        Multiset.map (β q (I r (i + n + 1) (i + n + 1))) '' S r i n (k + 1) := by
  have hr : i + n + 1 < r := hp ▸ p.2
  set e := I r (i + n + 1) (i + n + 1) with he
  ext s
  constructor
  · rintro ⟨hpos, hsum, hcard⟩
    have hsp : s.sum p = 1 := by rw [hsum]; simp only [I]; rw [if_pos (by omega)]
    obtain ⟨x0, s', rfl, hx0, hs'⟩ := L r s p hsp
    have hx0le : x0 ≤ I r i (i + (n + 1)) := hsum ▸ le_of_mem r _ x0 (Multiset.mem_cons_self _ _)
    obtain ⟨a, b, hia, hab, hb, hbr, rfl⟩ :=
      H1 r i _ x0 (hpos x0 (Multiset.mem_cons_self _ _)) hx0le
    have hb' : b = i + n + 1 := by
      simp only [I] at hx0
      split_ifs at hx0; omega
    subst hb'
    rw [Multiset.sum_cons] at hsum
    rw [Multiset.card_cons] at hcard
    have hpos' : ∀ x ∈ s', IsPositiveRoot r x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    by_cases ha : a = i + n + 1
    · subst ha
      left
      refine ⟨s', ⟨hpos', ?_, by omega⟩, rfl⟩
      rw [show i + (n + 1) = i + n + 1 from rfl, I_succ r i (i + n) (by omega), add_comm] at hsum
      exact add_right_cancel hsum
    · right
      have hsum' : I r a (i + n) + s'.sum = I r i (i + n) := by
        rw [show i + (n + 1) = i + n + 1 from rfl, I_succ r a (i + n) (by omega),
          I_succ r i (i + n) (by omega), add_right_comm] at hsum
        exact add_right_cancel hsum
      refine ⟨I r a (i + n) ::ₘ s', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact posI r a (i + n) (by omega) (by omega)
        · exact hpos' x hx
      · rw [Multiset.sum_cons, hsum']
      · rw [Multiset.card_cons]; omega
      · have hs0 : s'.sum q = 0 := by
          have := congrFun hsum' q
          simp only [Pi.add_apply, I] at this
          rw [if_pos (by omega), if_pos (by omega)] at this
          omega
        have hmap : s'.map (β q e) = s' := by
          conv_rhs => rw [← Multiset.map_id s']
          refine Multiset.map_congr rfl fun y hy => ?_
          have : y q ≤ s'.sum q := le_of_mem r s' y hy q
          simp [β, show y q = 0 by omega]
        have hβ : β q e (I r a (i + n)) = I r a (i + n + 1) := by
          have : I r a (i + n) q = 1 := by simp only [I]; rw [if_pos (by omega)]
          rw [I_succ r a (i + n) (by omega)]
          simp [β, this, he]
        show Multiset.map (β q e) (I r a (i + n) ::ₘ s') = _
        rw [Multiset.map_cons, hmap, hβ]
  · rintro (⟨s, ⟨hpos, hsum, hcard⟩, rfl⟩ | ⟨s, ⟨hpos, hsum, hcard⟩, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact posI r _ _ le_rfl hr
        · exact hpos x hx
      · rw [Multiset.sum_cons, hsum, show i + (n + 1) = i + n + 1 from rfl,
          I_succ r i (i + n) (by omega), add_comm]
      · rw [Multiset.card_cons, hcard]
    · have hsq : s.sum q = 1 := by rw [hsum]; simp only [I]; rw [if_pos (by omega)]
      obtain ⟨x0, s', rfl, hx0, hs'⟩ := L r s q hsq
      have hx0le : x0 ≤ I r i (i + n) := hsum ▸ le_of_mem r _ x0 (Multiset.mem_cons_self _ _)
      obtain ⟨a, b, hia, hab, hb, hbr, rfl⟩ :=
        H1 r i _ x0 (hpos x0 (Multiset.mem_cons_self _ _)) hx0le
      have hb' : b = i + n := by
        simp only [I] at hx0
        split_ifs at hx0; omega
      subst hb'
      have hmap : s'.map (β q e) = s' := by
        conv_rhs => rw [← Multiset.map_id s']
        refine Multiset.map_congr rfl fun y hy => ?_
        simp [β, hs' y hy]
      have hβ : β q e (I r a (i + n)) = I r a (i + n + 1) := by
        rw [I_succ r a (i + n) (by omega)]
        simp [β, hx0, he]
      show Multiset.map (β q e) (I r a (i + n) ::ₘ s') ∈ S r i (n + 1) (k + 1)
      rw [Multiset.map_cons, hmap, hβ]
      rw [Multiset.sum_cons] at hsum
      rw [Multiset.card_cons] at hcard
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact posI r _ _ (by omega) hr
        · exact hpos x (Multiset.mem_cons_of_mem hx)
      · rw [Multiset.sum_cons, show i + (n + 1) = i + n + 1 from rfl,
          I_succ r a (i + n) (by omega), I_succ r i (i + n) (by omega), ← hsum, add_right_comm]
      · rw [Multiset.card_cons, hcard]

theorem base (r i k : ℕ) (h : i < r) (s : Multiset (Fin r → ℕ)) (hs : s ∈ S r i 0 k) :
    s = {I r i i} ∧ k = 1 := by
  obtain ⟨hpos, hsum, hcard⟩ := hs
  have hsq : s.sum ⟨i, h⟩ = 1 := by rw [hsum]; simp [I]
  obtain ⟨x0, s', rfl, hx0, hs'⟩ := L r s _ hsq
  have hx0le : x0 ≤ I r i (i + 0) := hsum ▸ le_of_mem r _ x0 (Multiset.mem_cons_self _ _)
  obtain ⟨a, b, hia, hab, hb, hbr, rfl⟩ := H1 r i _ x0 (hpos x0 (Multiset.mem_cons_self _ _)) hx0le
  obtain rfl : i = a := by omega
  obtain rfl : i = b := by omega
  rw [Multiset.sum_cons, add_zero] at hsum
  have hs0 : s'.sum = 0 := by
    have h2 : I r i i + s'.sum = I r i i + 0 := by rw [hsum, add_zero]
    exact add_left_cancel h2
  have hs'0 : s' = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
    have hy1 := le_of_mem r s' y hy
    rw [hs0] at hy1
    have hy0 : y ≤ I r i i := le_trans hy1 (fun _ => Nat.zero_le _)
    obtain ⟨c, d, hc, hcd, hd, hdr, rfl⟩ :=
      H1 r i _ y (hpos y (Multiset.mem_cons_of_mem hy)) hy0
    have h3 : I r c d ⟨c, by omega⟩ ≤ 0 := hy1 ⟨c, by omega⟩
    simp [I, hcd] at h3
  subst hs'0
  refine ⟨rfl, ?_⟩
  simpa using hcard.symm

theorem count (r i : ℕ) : ∀ n : ℕ, i + n < r → ∀ k : ℕ,
    (S r i n k).Finite ∧ (S r i n k).ncard = if k = 0 then 0 else n.choose (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro h k
    by_cases hk : k = 1
    · subst hk
      have : S r i 0 1 = {{I r i i}} := by
        ext s
        constructor
        · intro hs
          exact (base r i 1 (by omega) s hs).1
        · rintro rfl
          refine ⟨?_, by simp, by simp⟩
          intro x hx
          rw [Multiset.mem_singleton] at hx
          subst hx
          exact posI r i i le_rfl (by omega)
      rw [this]
      simp
    · have : S r i 0 k = ∅ := by
        ext s
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hs
        exact hk (base r i k (by omega) s hs).2
      rw [this]
      refine ⟨Set.finite_empty, ?_⟩
      rw [Set.ncard_empty]
      split_ifs with h0
      · rfl
      · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ n ih =>
    intro h k
    cases k with
    | zero =>
      rw [S_zero r i (n + 1) h]
      simp
    | succ k =>
      obtain ⟨hf1, hc1⟩ := ih (by omega) k
      obtain ⟨hf2, hc2⟩ := ih (by omega) (k + 1)
      obtain ⟨q, hq⟩ : ∃ q : Fin r, (q : ℕ) = i + n := ⟨⟨i + n, by omega⟩, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : Fin r, (p : ℕ) = i + n + 1 := ⟨⟨i + n + 1, by omega⟩, rfl⟩
      rw [step r i n q p hq hp k]
      set e := I r (i + n + 1) (i + n + 1) with he
      have hzero : ∀ m, ∀ s ∈ S r i n m, ∀ x ∈ s, x p = 0 := by
        rintro m s ⟨-, hsum, -⟩ x hx
        have : x p ≤ s.sum p := le_of_mem r s x hx p
        rw [hsum] at this
        simp only [I] at this
        rw [if_neg (by omega)] at this
        omega
      have hinj : Set.InjOn (Multiset.map (β q e)) (S r i n (k + 1)) := by
        have hleft : ∀ s ∈ S r i n (k + 1),
            (s.map (β q e)).map (fun x => Function.update x p 0) = s := by
          intro s hs
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id s]
          refine Multiset.map_congr rfl fun x hx => ?_
          have hxp := hzero _ s hs x hx
          funext t
          simp only [Function.comp_apply, β, id]
          by_cases ht : t = p
          · subst ht
            simp [hxp]
          · have het : e t = 0 := by
              simp only [he, I]
              rw [if_neg]
              intro hcon
              exact ht (Fin.ext (by omega))
            split_ifs <;> simp [ht, het]
        intro s hs t ht hst
        rw [← hleft s hs, ← hleft t ht, hst]
      have hdisj : Disjoint ((fun s => e ::ₘ s) '' S r i n k)
          (Multiset.map (β q e) '' S r i n (k + 1)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s1, -, rfl⟩ ⟨s2, hs2, h12⟩
        have hmem : e ∈ Multiset.map (β q e) s2 := by
          rw [h12]
          exact Multiset.mem_cons_self _ _
        obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.1 hmem
        have hxp := hzero _ s2 hs2 x hx
        have hep : e p = 1 := by simp only [he, I]; rw [if_pos (by omega)]
        simp only [β] at hxe
        split_ifs at hxe with hx0
        · rw [hxe] at hxp
          omega
        · have hx00 : x = 0 := by
            have h2 : x + e = 0 + e := by rw [hxe, zero_add]
            exact add_right_cancel h2
          exact hx0 (by rw [hx00]; rfl)
      refine ⟨(hf1.image _).union (hf2.image _), ?_⟩
      rw [Set.ncard_union_eq hdisj (hf1.image _) (hf2.image _),
        Set.ncard_image_of_injective _ (fun a b hab => (Multiset.cons_inj_right _).1 hab),
        Set.InjOn.ncard_image hinj, hc1, hc2]
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_succ_succ]

end OMA.Proof_arxiv_1905_10319

open OMA.S_arxiv_1905_10319 OMA.Proof_arxiv_1905_10319 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_10319.main := by
  intro r i j hij
  have hlt := Fin.lt_def.1 hij
  have hμ : (fun t : Fin r => if i ≤ t ∧ t ≤ j then 1 else 0) =
      I r i (i + ((j : ℕ) - (i : ℕ))) := by
    funext t
    simp only [I, Fin.le_def]
    congr 1
    simp only [eq_iff_iff]
    constructor <;> intro h <;> omega
  have hsum : (∑ t : Fin r, if i ≤ t ∧ t ≤ j then 1 else 0) = (j : ℕ) - (i : ℕ) + 1 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun t : Fin r => i ≤ t ∧ t ≤ j) = Finset.Icc i j := by
      ext t
      simp
    rw [this]
    simp
    omega
  unfold kostantQ
  rw [hsum, hμ]
  set n := (j : ℕ) - (i : ℕ) with hn
  have hcount : ∀ k, kostantCount r (I r i (i + n)) k = if k = 0 then 0 else n.choose (k - 1) := by
    intro k
    have := (count r i n (by omega) k).2
    rw [← this, ← Nat.card_coe_set_eq]
    rfl
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, hcount]
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_one_add_X_pow]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_id]
    split_ifs with h
    · rfl
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
