import OMAReductions.R_SnakeInBox_coil_upper_bound_R1
import Mathlib
/-!
# Zémor's upper bound on the longest induced cycle in the hypercube

Formalization of Theorem 1.1 of Gilles Zémor, An upper bound on the size of the
snake-in-the-box, Combinatorica 17 (1997), 287–298, doi:10.1007/BF01200911.

An edge count reduces the result to a lower bound on the sum of the degrees in
the complement of the cycle. Short segments produce q8 witnesses. Pairs
with a common witness give further contributions by translating the two
segments. The proof uses fixed blocks of 18 vertices to pack marked segments,
and accounts for the leftover vertices in the additive constant.
-/

namespace CoilBound

open SimpleGraph
open scoped symmDiff BigOperators

abbrev q15 (n : ℕ) := Finset (Fin n)

def q1 {n : ℕ} (v : q15 n) (a : Fin n) : q15 n := v ∆ {a}

@[simp] lemma q11 {n : ℕ} (v : q15 n) (a : Fin n) :
    q1 (q1 v a) a = v := by simp [q1, symmDiff_symmDiff_cancel_right]

lemma q23 {n : ℕ} (v : q15 n) (a b : Fin n) :
    q1 (q1 v a) b = q1 (q1 v b) a := by rw [q1, q1, q1, q1, symmDiff_right_comm]

lemma q38 {n : ℕ} {v w : q15 n} {a : Fin n} :
    q1 v a = q1 w a ↔ v = w := symmDiff_left_inj

lemma q28 {n : ℕ} {v : q15 n} {a b : Fin n} :
    q1 v a = q1 v b ↔ a = b := by simp [q1, symmDiff_right_inj]

lemma q135 {n : ℕ} (v : q15 n) (a : Fin n) : q1 v a ≠ v := by
  simp [q1, symmDiff_eq_left]

lemma q18 {n : ℕ} {v w : q15 n} :
    (SnakeInBox.Hypercube n).Adj v w ↔ ∃ a : Fin n, q1 v a = w := by
  rw [SnakeInBox.Hypercube, fromRel_adj]
  simp only [symmDiff_comm w v, or_self]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    refine ⟨a, ?_⟩
    rw [q1, ← ha, symmDiff_symmDiff_cancel_left]
  · rintro ⟨a, rfl⟩
    refine ⟨(q135 v a).symm, ?_⟩
    simp [q1, symmDiff_symmDiff_cancel_left]

lemma q57 {n : ℕ} {v w : q15 n} (a : Fin n) :
    (SnakeInBox.Hypercube n).Adj (q1 v a) (q1 w a) ↔
      (SnakeInBox.Hypercube n).Adj v w := by
  simp only [q18, q23 v a, q38]

structure q4 (n L : ℕ) where
  length_min : 3 ≤ L
  vert : Fin L ↪ q15 n
  adj : ∀ i j : Fin L, (SnakeInBox.Hypercube n).Adj (vert i) (vert j) ↔
    (j.val = (i.val + 1) % L ∨ i.val = (j.val + 1) % L)

lemma q90 {n : ℕ} {u : q15 n}
    (p : (SnakeInBox.Hypercube n).Walk u u) (hc : p.IsCycle) (hi : p.toSubgraph.IsInduced) :
    Nonempty (q4 n p.length) := by
  let v : Fin p.length ↪ q15 n := ⟨fun i => p.getVert i.val, by
    intro a b hab
    apply Fin.ext
    exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hab⟩
  have hmod (i : ℕ) (h : i < p.length) :
      p.getVert (i+1) = p.getVert ((i+1) % p.length) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
    · change i+1 = p.length at heq
      rw [heq, Nat.mod_self, p.getVert_length, p.getVert_zero]
    · rw [Nat.mod_eq_of_lt hlt]
  refine ⟨⟨hc.three_le_length, v, fun a b => ?_⟩⟩
  change (SnakeInBox.Hypercube n).Adj (p.getVert a) (p.getVert b) ↔ _
  have hl : 0 < p.length := by have := hc.three_le_length; omega
  constructor
  · intro h
    have ha := p.mem_verts_toSubgraph.mpr (p.getVert_mem_support a)
    have hb := p.mem_verts_toSubgraph.mpr (p.getVert_mem_support b)
    obtain ⟨i, he, hit⟩ := (p.toSubgraph_adj_iff).mp (hi ha hb h)
    rw [hmod i hit] at he
    rcases Sym2.eq_iff.mp he with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · have h₁ : i = a.val := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) ha'
      have h₂ : (i+1) % p.length = b.val :=
        hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := Nat.mod_lt (i+1) hl; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hb'
      exact Or.inl (h₂.symm.trans (by rw [h₁]))
    · have h₁ : i = b.val := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hb'
      have h₂ : (i+1) % p.length = a.val :=
        hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := Nat.mod_lt (i+1) hl; omega) (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) ha'
      exact Or.inr (h₂.symm.trans (by rw [h₁]))
  · rintro (h | h)
    · rw [h, ← hmod a a.isLt]
      exact p.adj_getVert_succ a.isLt
    · rw [h, ← hmod b b.isLt]
      exact (p.adj_getVert_succ b.isLt).symm

variable {n L : ℕ} (C : q4 n L)

def q4.q64 (i : ℤ) : Fin L :=
  ⟨(i % (L : ℤ)).toNat, by
    have hL : (0 : ℤ) < L := by have := C.length_min; omega
    have h₁ := Int.emod_nonneg i (ne_of_gt hL)
    have h₂ := Int.emod_lt_of_pos i hL
    omega⟩

def q4.q2 (i : ℤ) : q15 n := C.vert (C.q64 i)

def q4.q12 : Finset (q15 n) := Finset.univ.map C.vert

lemma q4.q34 (v : q15 n) : v ∈ C.q12 ↔ ∃ i : Fin L, C.vert i = v := by
  simp [q4.q12]

@[simp] lemma q4.q101 (i : ℤ) : C.q2 i ∈ C.q12 :=
  (C.q34 _).mpr ⟨C.q64 i, rfl⟩

lemma q4.q75 (i : Fin L) : C.q64 i.val = i := by
  apply Fin.ext
  have h := i.isLt
  simp [q4.q64, Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : ℤ)) (by omega : (i.val : ℤ) < L)]

lemma q4.q108 {i j : ℤ} : C.q64 i = C.q64 j ↔ i ≡ j [ZMOD (L : ℤ)] := by
  have hL : (0 : ℤ) < L := by have := C.length_min; omega
  have hi := Int.emod_nonneg i (ne_of_gt hL)
  have hj := Int.emod_nonneg j (ne_of_gt hL)
  change _ ↔ i % (L : ℤ) = j % (L : ℤ)
  rw [← Fin.val_inj]
  change (i % (L : ℤ)).toNat = (j % (L : ℤ)).toNat ↔ _
  omega

lemma q4.q89 {i j : ℤ} : C.q2 i = C.q2 j ↔ i ≡ j [ZMOD (L : ℤ)] := by
  rw [q4.q2, q4.q2, C.vert.injective.eq_iff, C.q108]

lemma q4.q92 (i : ℤ) : (C.q64 (i+1)).val = ((C.q64 i).val+1) % L := by
  have hL : (0 : ℤ) < L := by have := C.length_min; omega
  have hi : 0 ≤ i % (L : ℤ) := Int.emod_nonneg i (ne_of_gt hL)
  have hconv : (((i % (L : ℤ)).toNat + 1 : ℕ) : ℤ) = i % (L : ℤ) + 1 := by omega
  change ((i+1) % (L : ℤ)).toNat = ((i % (L : ℤ)).toNat+1) % L
  rw [← Int.toNat_natCast (((i % (L : ℤ)).toNat+1) % L), Int.natCast_emod, hconv]
  congr 1
  rw [Int.add_emod i 1, Int.add_emod (i % (L : ℤ)) 1, Int.emod_emod]

lemma q4.q77 {i j : ℤ} :
    (SnakeInBox.Hypercube n).Adj (C.q2 i) (C.q2 j) ↔
      (j ≡ i+1 [ZMOD (L : ℤ)] ∨ i ≡ j+1 [ZMOD (L : ℤ)]) := by
  rw [q4.q2, q4.q2, C.adj, ← C.q92, ← C.q92]
  simp only [Fin.val_inj, C.q108]

lemma q4.q68 (i : ℤ) :
    (SnakeInBox.Hypercube n).Adj (C.q2 i) (C.q2 (i+1)) :=
  C.q77.mpr (Or.inl (Int.ModEq.refl _))

lemma q4.q29 (i : ℤ) (a : Fin n) :
    q1 (C.q2 i) a ∈ C.q12 ↔
      q1 (C.q2 i) a = C.q2 (i-1) ∨ q1 (C.q2 i) a = C.q2 (i+1) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (C.q34 _).mp h
    have he : C.q2 (j.val : ℤ) = q1 (C.q2 i) a := by
      simpa [q4.q2, C.q75] using hj
    have ha : (SnakeInBox.Hypercube n).Adj (C.q2 i) (C.q2 (j.val : ℤ)) :=
      q18.mpr ⟨a, he.symm⟩
    rcases C.q77.mp ha with hsucc | hprev
    · exact Or.inr (he.symm.trans (C.q89.mpr hsucc))
    · apply Or.inl
      rw [← he]
      apply C.q89.mpr
      have h := hprev.symm.sub (Int.ModEq.refl (1 : ℤ))
      convert h using 1 <;> ring
  · rintro (h | h) <;> rw [h] <;> exact C.q101 _

def q4.q3 : Finset (q15 n) := Finset.univ \ C.q12

def q4.q8 (v : q15 n) : ℕ :=
  (Finset.univ.filter fun a : Fin n => q1 v a ∈ C.q3).card

def q4.q14 : ℕ := ∑ v ∈ C.q3, C.q8 v

@[simp] lemma q4.q86 {v : q15 n} : v ∈ C.q3 ↔ v ∉ C.q12 := by
  simp [q4.q3]

lemma q4.q133 (v : q15 n) : C.q8 v ≤ n := by
  simpa [q4.q8] using
     (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
          (p := fun a => q1 v a ∈ C.q3))

end CoilBound


/- Edge counting on an induced cycle and its complement. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q4 n L)

lemma q63 {a b m : ℤ} (ha : a < b) (hb : b-a < m) : ¬ a ≡ b [ZMOD m] := by
  intro he
  have h0 := Int.emod_eq_zero_of_dvd he.dvd
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ b-a) hb] at h0
  omega

lemma q4.q105 {a b : ℤ} (ha : a < b) (hb : b-a < L) : C.q2 a ≠ C.q2 b :=
  fun he => q63 ha hb (C.q89.mp he)

lemma q4.q33 {a b : ℤ} (ha : a+2 ≤ b) (hb : b-a ≤ (L : ℤ)-2) :
    ¬ (SnakeInBox.Hypercube n).Adj (C.q2 a) (C.q2 b) := by
  intro h
  rcases C.q77.mp h with he | he
  · exact q63 (a := a+1) (b := b) (by omega) (by omega) he.symm
  · exact q63 (a := a) (b := b+1) (by omega) (by omega) he

noncomputable def q4.q9 (i : ℤ) : Fin n :=
  Classical.choose (q18.mp (C.q68 i))

lemma q4.q20 (i : ℤ) : q1 (C.q2 i) (C.q9 i) = C.q2 (i+1) :=
  Classical.choose_spec (q18.mp (C.q68 i))

lemma q4.q48 (i : ℤ) : q1 (C.q2 i) (C.q9 (i-1)) = C.q2 (i-1) := by
  have h := congrArg (fun v => q1 v (C.q9 (i-1))) (C.q20 (i-1))
  simp only [sub_add_cancel, q11] at h
  exact h.symm

lemma q4.q25 (i : ℤ) (a : Fin n) :
    q1 (C.q2 i) a ∈ C.q3 ↔ a ≠ C.q9 (i-1) ∧ a ≠ C.q9 i := by
  rw [C.q86, C.q29, ← C.q48 i, ← C.q20 i]
  simp [q28]

lemma q4.q27 (i : ℤ) : C.q9 i ≠ C.q9 (i+1) := by
  intro he
  have h := (C.q20 (i+1)).symm
  rw [← he, ← C.q20 i, q11] at h
  exact C.q105 (a := i) (b := i+1+1) (by omega)
    (by have := C.length_min; omega) h.symm

lemma q4.q95 (hL : 5 ≤ L) (i : ℤ) : C.q9 i ≠ C.q9 (i+1+1) := by
  intro he
  have h := (C.q20 (i+1+1)).symm
  rw [← he, ← C.q20 (i+1), ← C.q20 i, q23 (q1 _ _) (C.q9 (i+1)) (C.q9 i),
    q11] at h
  exact C.q33 (a := i) (b := i+1+1+1) (by omega) (by omega)
    (q18.mpr ⟨C.q9 (i+1), h.symm⟩)

lemma q4.q103 {u v w x : q15 n} (hu : u ∈ C.q12)
    (hv : v ∈ C.q12) (hw : w ∈ C.q12) (hx : x ∈ C.q12)
    (ha : (SnakeInBox.Hypercube n).Adj u v) (hb : (SnakeInBox.Hypercube n).Adj u w)
    (hc : (SnakeInBox.Hypercube n).Adj u x) (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) : False := by
  obtain ⟨i, rfl⟩ := (C.q34 u).mp hu
  have hi : C.q2 (i.val : ℤ) = C.vert i := by simp [q4.q2, C.q75]
  rw [← hi] at ha hb hc
  obtain ⟨a, rfl⟩ := q18.mp ha
  obtain ⟨b, rfl⟩ := q18.mp hb
  obtain ⟨c, rfl⟩ := q18.mp hc
  rcases (C.q29 _ _).mp hv with hv | hv <;>
    rcases (C.q29 _ _).mp hw with hw | hw <;>
    rcases (C.q29 _ _).mp hx with hx | hx <;> aesop

lemma q4.q83 {u v w x : q15 n}
    (ha : (SnakeInBox.Hypercube n).Adj u v) (hb : (SnakeInBox.Hypercube n).Adj u w)
    (hc : (SnakeInBox.Hypercube n).Adj u x)
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) :
    n ≤ C.q8 u + C.q8 v + C.q8 w + C.q8 x := by
  let T (z : q15 n) := (univ : Finset (Fin n)).filter fun a => q1 z a ∈ C.q3
  have hcover : univ ⊆ T u ∪ T v ∪ T w ∪ T x := by
    intro a _
    by_contra hn
    simp only [mem_union, T, mem_filter, mem_univ, true_and, C.q86, not_or,
      not_not] at hn
    exact C.q103 hn.1.1.1 hn.1.1.2 hn.1.2 hn.2
      ((q57 a).mpr ha) ((q57 a).mpr hb) ((q57 a).mpr hc)
      (fun h => hvw (q38.mp h)) (fun h => hvx (q38.mp h))
      (fun h => hwx (q38.mp h))
  have h0 := card_le_card hcover
  have h1 := card_union_le (T u ∪ T v ∪ T w) (T x)
  have h2 := card_union_le (T u ∪ T v) (T w)
  have h3 := card_union_le (T u) (T v)
  simp only [card_univ, Fintype.card_fin] at h0
  change n ≤ (T u).card + (T v).card + (T w).card + (T x).card
  omega

lemma q4.q39 {u : q15 n} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n ≤ 4 * C.q8 u ∨ n ≤ 4 * C.q8 (q1 u a) ∨
      n ≤ 4 * C.q8 (q1 u b) ∨ n ≤ 4 * C.q8 (q1 u c) := by
  have h := C.q83 (u := u) (q18.mpr ⟨a, rfl⟩) (q18.mpr ⟨b, rfl⟩)
    (q18.mpr ⟨c, rfl⟩) (fun h => hab (q28.mp h))
    (fun h => hac (q28.mp h)) (fun h => hbc (q28.mp h))
  omega

lemma q4.q114 (i : ℤ) : C.q8 (C.q2 i) = n - 2 := by
  have hne : C.q9 (i-1) ≠ C.q9 i := by
    simpa only [sub_add_cancel] using C.q27 (i-1)
  let t : Finset (Fin n) := {C.q9 (i-1), C.q9 i}
  have ht : t.card = 2 := by simp [t, hne]
  have h : univ.filter (fun a : Fin n => q1 (C.q2 i) a ∈ C.q3) = univ \ t := by
    ext a
    simp [t, C.q25, not_or]
  rw [q4.q8, h, card_sdiff_of_subset (subset_univ _), ht, card_univ, Fintype.card_fin]

lemma q4.q59 : C.q12.card = L := by
  simp [q4.q12]

lemma q4.q124 : C.q3.card = 2 ^ n - L := by
  rw [q4.q3, card_sdiff_of_subset (subset_univ _), C.q59, card_univ,
    Fintype.card_finset, Fintype.card_fin]

def q4.q44 : Finset (q15 n × Fin n) :=
  (C.q3 ×ˢ univ).filter fun q => q1 q.1 q.2 ∈ C.q12

def q4.q54 : Finset (q15 n × Fin n) :=
  (C.q12 ×ˢ univ).filter fun q => q1 q.1 q.2 ∈ C.q3

lemma q4.q116 : C.q44.card = C.q54.card := by
  let f (q : q15 n × Fin n) : q15 n × Fin n := (q1 q.1 q.2, q.2)
  have hff (q : q15 n × Fin n) : f (f q) = q := by
    rcases q with ⟨v,a⟩
    simp [f]
  refine card_nbij' (s := C.q44) (t := C.q54) f f ?_ ?_ (fun q _ => hff q)
    (fun q _ => hff q)
  · intro q h
    simp only [Finset.mem_coe, q4.q44, mem_filter, mem_product, mem_univ, and_true] at h
    simpa only [Finset.mem_coe, q4.q54, mem_filter, mem_product, mem_univ, and_true, f,
      q11] using h.symm
  · intro q h
    simp only [Finset.mem_coe, q4.q54, mem_filter, mem_product, mem_univ, and_true] at h
    simpa only [Finset.mem_coe, q4.q44, mem_filter, mem_product, mem_univ, and_true, f,
      q11] using h.symm

lemma q17 {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    ((s ×ˢ t).filter fun q => P q.1 q.2).card = ∑ a ∈ s, (t.filter (P a)).card := by
  classical
  rw [card_eq_sum_ones]
  simp only [sum_filter, sum_product, card_eq_sum_ones]

lemma q4.q82 :
    L * (n - 2) + C.q14 + L * n = 2 ^ n * n := by
  have hIn : C.q54.card = L * (n-2) := by
    rw [q4.q54, q17 C.q12 univ (fun v (a : Fin n) => q1 v a ∈ C.q3)]
    change (∑ v ∈ C.q12, C.q8 v) = _
    have hdeg (v : q15 n) (hv : v ∈ C.q12) : C.q8 v = n - 2 := by
      obtain ⟨i, rfl⟩ := (C.q34 v).mp hv
      simpa [q4.q2, C.q75] using C.q114 (i.val : ℤ)
    rw [sum_congr rfl hdeg]
    simp [C.q59]
  have hOut : C.q44.card + C.q14 = (2^n-L)*n := by
    rw [q4.q44, q17 C.q3 univ (fun v (a : Fin n) => q1 v a ∈ C.q12),
      q4.q14, ← sum_add_distrib]
    calc
      (∑ x ∈ C.q3, ((univ.filter fun a : Fin n => q1 x a ∈ C.q12).card + C.q8 x))
          = ∑ _x ∈ C.q3, n := by
            apply sum_congr rfl
            intro x hx
            simpa [q4.q8] using
              (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
                (p := fun a => q1 x a ∈ C.q12))
      _ = _ := by simp [C.q124]
  have hL : L ≤ 2^n := by simpa [C.q59, Fintype.card_finset] using
    (card_le_univ C.q12 : C.q12.card ≤ Fintype.card (q15 n))
  rw [C.q116, hIn] at hOut
  rw [hOut, ← Nat.add_mul, Nat.sub_add_cancel hL]

end CoilBound

/- Local external stars in short segments of a coil. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q4 n L)

lemma q4.q10 (hL : 5 ≤ L) {i j : ℤ} (h1 : i+1 ≤ j) (h2 : j ≤ i+2) :
    C.q9 i ≠ C.q9 j := by
  by_cases h : j = i+1
  · rw [h]
    exact C.q27 i
  · have h' : j = i+1+1 := by omega
    rw [h']
    exact C.q95 hL i

def q4.q31 (i j : ℤ) : Prop :=
  q1 (C.q2 i) (C.q9 j) ∈ C.q3 ∧
    n ≤ 4 * C.q8 (q1 (C.q2 i) (C.q9 j))

def q4.q51 (p q : ℤ) : Prop :=
  ∃ i j : ℤ, p ≤ i ∧ i ≤ q ∧ p ≤ j ∧ j < q ∧ i-6 ≤ j ∧ j ≤ i+5 ∧ C.q31 i j

lemma q4.q45 {p q p' q' : ℤ} (hp : p' ≤ p) (hq : q ≤ q')
    (h : C.q51 p q) : C.q51 p' q' := by
  obtain ⟨i,j,hi,hii,hj,hjj,hl,hr,hm⟩ := h
  exact ⟨i,j,by omega,by omega,by omega,by omega,hl,hr,hm⟩

lemma q4.q99 {p q i j : ℤ} (hp : p ≤ i) (hq : i ≤ q)
    (hp' : p ≤ j) (hq' : j < q) (hnear : i-6 ≤ j ∧ j ≤ i+5)
    (ho : q1 (C.q2 i) (C.q9 j) ∈ C.q3)
    (hh : n ≤ 4 * C.q8 (q1 (C.q2 i) (C.q9 j))) : C.q51 p q :=
  ⟨i,j,hp,hq,hp',hq',hnear.1,hnear.2,ho,hh⟩

lemma q4.q19 (p k : ℤ) :
    C.q2 (p+(k+1)) = q1 (C.q2 (p+k)) (C.q9 (p+k)) := by
  rw [← add_assoc, C.q20]

lemma q4.q7 (p i : ℤ) (a : Fin n) :
    q1 (C.q2 (p+i)) a ∈ C.q3 ↔
      a ≠ C.q9 (p+(i-1)) ∧ a ≠ C.q9 (p+i) := by
  rw [C.q25]
  have h : p+i-1 = p+(i-1) := by ring
  rw [h]

set_option maxHeartbeats 400000 in
lemma q4.q65 (hL : 9 ≤ L) (p : ℤ) (had : C.q9 p ≠ C.q9 (p+3)) :
    C.q51 p (p+4) ∨
      (C.q9 (p-1) = C.q9 (p+3) ∧ C.q9 (p+4) = C.q9 p) ∨
      (C.q9 (p-1) = C.q9 (p+2) ∧ C.q9 (p+4) = C.q9 (p+1)) := by
  let v (i : ℤ) := C.q2 (p+i)
  let e (i : ℤ) := C.q9 (p+i)
  let x := e (-1)
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  let y := e 4
  have hab : a ≠ b := C.q10 (i := p+0) (j := p+1) (by omega) (by omega) (by omega)
  have hbc : b ≠ c := C.q10 (i := p+1) (j := p+2) (by omega) (by omega) (by omega)
  have hcd : c ≠ d := C.q10 (i := p+2) (j := p+3) (by omega) (by omega) (by omega)
  have hac : a ≠ c := C.q10 (i := p+0) (j := p+2) (by omega) (by omega) (by omega)
  have hbd : b ≠ d := C.q10 (i := p+1) (j := p+3) (by omega) (by omega) (by omega)
  have had' : a ≠ d := by simpa only [a,d,e,add_zero] using had
  have hxb : x ≠ b := C.q10 (i := p+(-1)) (j := p+1) (by omega) (by omega) (by omega)
  have hyc : y ≠ c := (C.q10 (i := p+2) (j := p+4) (by omega) (by omega) (by omega)).symm
  have h1 : v 1 = q1 (v 0) a := C.q19 p 0
  have h2 : v 2 = q1 (v 1) b := C.q19 p 1
  have h3 : v 3 = q1 (v 2) c := C.q19 p 2
  have h4 : v 4 = q1 (v 3) d := C.q19 p 3
  have q31 (i j : ℤ) (hi : 0 ≤ i ∧ i ≤ 4) (hj : 0 ≤ j ∧ j < 4)
      (ho : q1 (v i) (e j) ∈ C.q3)
      (hh : n ≤ 4 * C.q8 (q1 (v i) (e j))) : C.q51 p (p+4) :=
    C.q99 (i := p+i) (j := p+j) (by omega) (by omega) (by omega) (by omega)
      (by omega) ho hh
  by_cases hxd : x = d
  · by_cases hya : y = a
    · right
      left
      simpa only [x,d,y,a,e,add_zero,sub_eq_add_neg] using And.intro hxd hya
    · left
      have hout0 : q1 (v 0) b ∈ C.q3 := (C.q7 p 0 b).mpr ⟨hxb.symm, hab.symm⟩
      have hout1 : q1 (v 0) c ∈ C.q3 := by
        apply (C.q7 p 0 c).mpr
        refine ⟨?_, hac.symm⟩
        change c ≠ x
        rw [hxd]
        exact hcd
      have hout3 : q1 (v 3) a ∈ C.q3 := (C.q7 p 3 a).mpr ⟨hac, had'⟩
      have hout4 : q1 (v 4) a ∈ C.q3 := (C.q7 p 4 a).mpr ⟨had', (Ne.symm hya)⟩
      have hfa : q1 (q1 (v 3) a) d = q1 (v 4) a := by rw [h4, q23]
      have hfb : q1 (q1 (v 3) a) b = q1 (v 0) c := by
        rw [h3,h2,h1]
        calc
          _ = q1 (q1 (q1 (q1 (q1 (v 0) a) a) b) b) c := by unfold q1; ac_rfl
          _ = _ := by simp
      have hfc : q1 (q1 (v 3) a) c = q1 (v 0) b := by
        rw [h3,h2,h1]
        calc
          _ = q1 (q1 (q1 (q1 (q1 (v 0) a) a) c) c) b := by unfold q1; ac_rfl
          _ = _ := by simp
      rcases C.q39 (u := q1 (v 3) a) hbd.symm hcd.symm hbc with h | h | h | h
      · exact q31 3 0 (by norm_num) (by norm_num) hout3 h
      · exact q31 4 0 (by norm_num) (by norm_num) hout4 (hfa ▸ h)
      · exact q31 0 2 (by norm_num) (by norm_num) hout1 (hfb ▸ h)
      · exact q31 0 1 (by norm_num) (by norm_num) hout0 (hfc ▸ h)
  · by_cases hyb : y = b
    · by_cases hxc : x = c
      · right
        right
        simpa only [x,c,y,b,e,sub_eq_add_neg] using And.intro hxc hyb
      · left
        have hout0 : q1 (v 0) b ∈ C.q3 := (C.q7 p 0 b).mpr ⟨hxb.symm, hab.symm⟩
        have hout1 : q1 (v 0) c ∈ C.q3 := (C.q7 p 0 c).mpr ⟨(Ne.symm hxc), hac.symm⟩
        have hout3 : q1 (v 3) a ∈ C.q3 := (C.q7 p 3 a).mpr ⟨hac, had'⟩
        have hout4 : q1 (v 4) a ∈ C.q3 := by
          apply (C.q7 p 4 a).mpr
          refine ⟨had', ?_⟩
          change a ≠ y
          rwa [hyb]
        have hfa : q1 (q1 (v 3) a) d = q1 (v 4) a := by rw [h4, q23]
        have hfb : q1 (q1 (v 3) a) b = q1 (v 0) c := by
          rw [h3,h2,h1]
          calc
            _ = q1 (q1 (q1 (q1 (q1 (v 0) a) a) b) b) c := by unfold q1; ac_rfl
            _ = _ := by simp
        have hfc : q1 (q1 (v 3) a) c = q1 (v 0) b := by
          rw [h3,h2,h1]
          calc
            _ = q1 (q1 (q1 (q1 (q1 (v 0) a) a) c) c) b := by unfold q1; ac_rfl
            _ = _ := by simp
        rcases C.q39 (u := q1 (v 3) a) hbd.symm hcd.symm hbc with h | h | h | h
        · exact q31 3 0 (by norm_num) (by norm_num) hout3 h
        · exact q31 4 0 (by norm_num) (by norm_num) hout4 (hfa ▸ h)
        · exact q31 0 2 (by norm_num) (by norm_num) hout1 (hfb ▸ h)
        · exact q31 0 1 (by norm_num) (by norm_num) hout0 (hfc ▸ h)
    · left
      have hout0 : q1 (v 0) d ∈ C.q3 := (C.q7 p 0 d).mpr ⟨(Ne.symm hxd), had'.symm⟩
      have hout1 : q1 (v 1) d ∈ C.q3 := (C.q7 p 1 d).mpr ⟨had'.symm, hbd.symm⟩
      have houtb : q1 (v 4) b ∈ C.q3 := (C.q7 p 4 b).mpr ⟨hbd, (Ne.symm hyb)⟩
      have houtc : q1 (v 4) c ∈ C.q3 := (C.q7 p 4 c).mpr ⟨hcd, hyc.symm⟩
      have hf0 : q1 (q1 (v 1) d) a = q1 (v 0) d := by
        rw [q23 (v 1), h1, q11]
      have hfb : q1 (q1 (v 1) d) c = q1 (v 4) b := by
        rw [h4,h3,h2]
        symm
        calc
          _ = q1 (q1 (q1 (q1 (v 1) b) b) d) c := by unfold q1; ac_rfl
          _ = _ := by simp
      have hfc : q1 (q1 (v 1) d) b = q1 (v 4) c := by
        rw [h4,h3,h2]
        symm
        calc
          _ = q1 (q1 (q1 (q1 (v 1) c) c) d) b := by unfold q1; ac_rfl
          _ = _ := by simp
      rcases C.q39 (u := q1 (v 1) d) hac hab hbc.symm with h | h | h | h
      · exact q31 1 3 (by norm_num) (by norm_num) hout1 h
      · exact q31 0 3 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q31 4 1 (by norm_num) (by norm_num) houtb (hfb ▸ h)
      · exact q31 4 2 (by norm_num) (by norm_num) houtc (hfc ▸ h)

set_option maxHeartbeats 600000 in
lemma q4.q71 (hL : 9 ≤ L) (p : ℤ) (had : C.q9 p ≠ C.q9 (p+3)) :
    C.q51 p (p+6) := by
  let v (i : ℤ) := C.q2 (p+i)
  let e (i : ℤ) := C.q9 (p+i)
  let x := e (-1)
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  let y := e 4
  let z := e 5
  have h1 : v 1 = q1 (v 0) a := C.q19 p 0
  have h2 : v 2 = q1 (v 1) b := C.q19 p 1
  have h3 : v 3 = q1 (v 2) c := C.q19 p 2
  have h4 : v 4 = q1 (v 3) d := C.q19 p 3
  have h5 : v 5 = q1 (v 4) y := C.q19 p 4
  have h6 : v 6 = q1 (v 5) z := C.q19 p 5
  have h0 : v 0 = q1 (v (-1)) x := by simpa [v,x,e] using C.q19 p (-1)
  have noEnd (r : Fin n) : v 6 ≠ q1 (v (-1)) r := by
    intro he
    apply C.q33 (a := p-1) (b := p+6) (by omega) (by omega)
    exact q18.mpr ⟨r, by simpa only [v, sub_eq_add_neg] using he.symm⟩
  have noMiddle (r : Fin n) : v 6 ≠ q1 (v 1) r := by
    intro he
    apply C.q33 (a := p+1) (b := p+6) (by omega) (by omega)
    exact q18.mpr ⟨r, he.symm⟩
  rcases C.q65 hL p had with hm | ⟨hxold, hyold⟩ | ⟨hxold,hyold⟩
  · exact C.q45 le_rfl (by omega) hm
  · have hx : x = d := by simpa only [x,d,e,sub_eq_add_neg] using hxold
    have hy : y = a := by simpa only [y,a,e,add_zero] using hyold
    have hshift : C.q9 (p+1) ≠ C.q9 (p+1+3) := by
      have h : b ≠ a := by simpa [a,b,e] using (C.q27 p).symm
      have h' : b ≠ y := by simpa only [hy] using h
      change C.q9 (p+1) ≠ C.q9 (p+1+3)
      convert h' using 2 <;> ring
    have hzb : z ≠ b := by
      intro hz
      apply noEnd c
      rw [h6,h5,h4,h3,h2,h1,h0,hx,hy,hz]
      calc
        _ = q1 (q1 (q1 (q1 (q1 (q1 (q1 (v (-1)) a) a) b) b) d) d) c := by
          unfold q1
          ac_rfl
        _ = _ := by simp
    rcases C.q65 hL (p+1) hshift with hm | ⟨_,hh⟩ | ⟨hh,_⟩
    · exact C.q45 (by omega) (by omega) hm
    · exfalso
      apply hzb
      convert hh using 2 <;> ring
    · exfalso
      apply had
      convert hh using 2 <;> ring
  · have hx : x = c := by simpa only [x,c,e,sub_eq_add_neg] using hxold
    have hy : y = b := by simpa only [y,b,e] using hyold
    have hza : z ≠ a := by
      intro hz
      apply noEnd d
      rw [h6,h5,h4,h3,h2,h1,h0,hx,hy,hz]
      calc
        _ = q1 (q1 (q1 (q1 (q1 (q1 (q1 (v (-1)) a) a) b) b) c) c) d := by
          unfold q1
          ac_rfl
        _ = _ := by simp
    have hzc : z ≠ c := by
      intro hz
      apply noMiddle d
      rw [h6,h5,h4,h3,h2,hy,hz]
      calc
        _ = q1 (q1 (q1 (q1 (q1 (v 1) b) b) c) c) d := by unfold q1; ac_rfl
        _ = _ := by simp
    have hzb : z ≠ b := by
      have h : z ≠ y := (C.q10 (i := p+4) (j := p+5) (by omega) (by omega) (by omega)).symm
      exact hy ▸ h
    have hzd : z ≠ d := (C.q10 (i := p+3) (j := p+5) (by omega) (by omega) (by omega)).symm
    have hab : a ≠ b := by simpa [a,b,e] using C.q27 p
    have hac : a ≠ c := C.q10 (i := p+0) (j := p+2) (by omega) (by omega) (by omega)
    have hbc : b ≠ c := C.q10 (i := p+1) (j := p+2) (by omega) (by omega) (by omega)
    have hbd : b ≠ d := C.q10 (i := p+1) (j := p+3) (by omega) (by omega) (by omega)
    have hcd : c ≠ d := C.q10 (i := p+2) (j := p+3) (by omega) (by omega) (by omega)
    have had' : a ≠ d := by simpa only [a,d,e,add_zero] using had
    have hf0 : q1 (q1 (v 1) z) a = q1 (v 0) z := by
      rw [q23 (v 1), h1, q11]
    have hf2 : q1 (q1 (v 1) z) b = q1 (v 2) z := by rw [h2, q23]
    have hfc : q1 (q1 (v 1) z) c = q1 (v 6) d := by
      rw [h6,h5,h4,h3,h2,hy]
      symm
      calc
        _ = q1 (q1 (q1 (q1 (q1 (q1 (v 1) b) b) d) d) z) c := by
          unfold q1
          ac_rfl
        _ = _ := by simp
    have hfd : q1 (q1 (v 1) z) d = q1 (v 6) c := by
      rw [h6,h5,h4,h3,h2,hy]
      symm
      calc
        _ = q1 (q1 (q1 (q1 (q1 (q1 (v 1) b) b) c) c) z) d := by
          unfold q1
          ac_rfl
        _ = _ := by simp
    have hout0 : q1 (v 0) z ∈ C.q3 := by
      apply (C.q7 p 0 z).mpr
      change z ≠ x ∧ z ≠ a
      exact ⟨fun h => hzc (h.trans hx),hza⟩
    have hout1 : q1 (v 1) z ∈ C.q3 := (C.q7 p 1 z).mpr ⟨hza,hzb⟩
    have hout2 : q1 (v 2) z ∈ C.q3 := (C.q7 p 2 z).mpr ⟨hzb,hzc⟩
    have q31 (i j : ℤ) (hi : 0 ≤ i ∧ i ≤ 6) (hj : 0 ≤ j ∧ j < 6)
        (ho : q1 (v i) (e j) ∈ C.q3)
        (hh : n ≤ 4 * C.q8 (q1 (v i) (e j))) : C.q51 p (p+6) :=
      C.q99 (i := p+i) (j := p+j) (by omega) (by omega) (by omega) (by omega)
        (by omega) ho hh
    by_cases hw : c = e 6
    · have hout6 : q1 (v 6) d ∈ C.q3 := (C.q7 p 6 d).mpr
        ⟨hzd.symm, fun hh => hcd (hw.trans hh.symm)⟩
      rcases C.q39 (u := q1 (v 1) z) hab hac hbc with h | h | h | h
      · exact q31 1 5 (by norm_num) (by norm_num) hout1 h
      · exact q31 0 5 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q31 2 5 (by norm_num) (by norm_num) hout2 (hf2 ▸ h)
      · exact q31 6 3 (by norm_num) (by norm_num) hout6 (hfc ▸ h)
    · have hout6 : q1 (v 6) c ∈ C.q3 := (C.q7 p 6 c).mpr ⟨hzc.symm,hw⟩
      rcases C.q39 (u := q1 (v 1) z) hab had' hbd with h | h | h | h
      · exact q31 1 5 (by norm_num) (by norm_num) hout1 h
      · exact q31 0 5 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q31 2 5 (by norm_num) (by norm_num) hout2 (hf2 ▸ h)
      · exact q31 6 2 (by norm_num) (by norm_num) hout6 (hfd ▸ h)

lemma q4.q102 (hL : 9 ≤ L) (p : ℤ) : C.q51 p (p+7) := by
  by_cases hac : C.q9 p = C.q9 (p+3)
  · have hne : C.q9 (p+1) ≠ C.q9 (p+4) := by
      intro hb
      have e (k : ℤ) : C.q2 (p+(k+1)) = q1 (C.q2 (p+k)) (C.q9 (p+k)) :=
        C.q19 p k
      have he : C.q2 (p+5) = q1 (C.q2 p) (C.q9 (p+2)) := by
        have e' (k : ℤ) : C.q2 (p+(k+1)) = q1 (C.q2 (p+k)) (C.q9 (p+k)) := e k
        have e4 := e' 4
        have e3 := e' 3
        have e2 := e' 2
        have e1 := e' 1
        have e0 := e' 0
        norm_num at e4 e3 e2 e1 e0
        rw [e4, e3, e2, e1, e0, ← hac, ← hb]
        calc
          _ = q1 (q1 (q1 (q1 (q1 (C.q2 p) (C.q9 p)) (C.q9 p))
              (C.q9 (p+1))) (C.q9 (p+1))) (C.q9 (p+2)) := by unfold q1; ac_rfl
          _ = _ := by simp
      exact C.q33 (a := p) (b := p+5) (by omega) (by omega) (q18.mpr ⟨_, he.symm⟩)
    have hm := C.q71 hL (p+1) (by convert hne using 2 <;> ring)
    exact C.q45 (by omega) (by omega) hm
  · exact C.q45 le_rfl (by omega) (C.q71 hL p hac)
end CoilBound

/- Vertex-disjoint marked sections and the orientation of their marked edges. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q4 n L)

structure q0 (k : ℕ) where
  fits : 18*k ≤ L
  mid : Fin k → ℤ
  lower : ∀ i, (18 : ℤ) * i.val + 5 ≤ mid i
  upper : ∀ i, mid i ≤ (18 : ℤ) * i.val + 12
  label : Fin k → Fin n
  external : ∀ i, q1 (C.q2 (mid i)) (label i) ∈ C.q3
  high : ∀ i, n ≤ 4 * C.q8 (q1 (C.q2 (mid i)) (label i))
  dir : Fin k → ℤ
  dir_eq : ∀ i, dir i = 1 ∨ dir i = -1
  depth : Fin k → ℕ
  depth_bounds : ∀ i, 1 ≤ depth i ∧ depth i ≤ 5
  hit : ∀ i, q1 (C.q2 (mid i + dir i * (depth i : ℤ))) (label i) =
    C.q2 (mid i + dir i * ((depth i : ℤ)+1))

lemma q4.q127 {i j : ℤ} (hm : C.q31 i j) (h₁ : i-6 ≤ j) (h₂ : j ≤ i+5) :
    ∃ s : ℤ, ∃ d : ℕ, (s = 1 ∨ s = -1) ∧ 1 ≤ d ∧ d ≤ 5 ∧
      q1 (C.q2 (i+s*(d : ℤ))) (C.q9 j) = C.q2 (i+s*((d : ℤ)+1)) := by
  have he := (C.q25 i (C.q9 j)).mp hm.1
  have hp : j ≠ i-1 := fun hj => he.1 (congrArg C.q9 hj)
  have hq : j ≠ i := fun hj => he.2 (congrArg C.q9 hj)
  by_cases hh : i < j
  · refine ⟨1,(j-i).toNat,Or.inl rfl,by omega,by omega,?_⟩
    simp only [one_mul]
    have harith : i + (↑(j-i).toNat : ℤ) = j := by omega
    rw [harith, show i + ((↑(j-i).toNat : ℤ)+1) = j+1 by omega, C.q20]
  · refine ⟨-1,(i-j-1).toNat,Or.inr rfl,by omega,by omega,?_⟩
    simp only [neg_mul, one_mul]
    rw [show i + -(↑(i-j-1).toNat : ℤ) = j+1 by omega,
      show i + -((↑(i-j-1).toNat : ℤ)+1) = j by omega]
    simpa only [add_sub_cancel_right] using C.q48 (j+1)

lemma q4.q122 (hL : 9 ≤ L) : Nonempty (q0 C (L/18)) := by
  classical
  have hex (t : Fin (L/18)) :
      ∃ i j : ℤ, (18 : ℤ)*t.val+5 ≤ i ∧ i ≤ (18 : ℤ)*t.val+12 ∧
        i-6 ≤ j ∧ j ≤ i+5 ∧ C.q31 i j := by
    obtain ⟨i,j,h1,h2,_,_,h3,h4,hm⟩ := C.q102 hL (18*(t.val : ℤ)+5)
    exact ⟨i,j,h1,by omega,h3,h4,hm⟩
  choose i j hi hi' hj hj' hm using hex
  have hor (t : Fin (L/18)) := C.q127 (hm t) (hj t) (hj' t)
  choose s d hs hdp hdb hhit using hor
  exact ⟨⟨by omega,i,hi,hi',fun t => C.q9 (j t),fun t => (hm t).1,
    fun t => (hm t).2,s,hs,d,fun t => ⟨hdp t,hdb t⟩,hhit⟩⟩

variable {C} {k : ℕ} (P : q0 C k)

def q0.N (i : Fin k) : q15 n := q1 (C.q2 (P.mid i)) (P.label i)

def q0.q40 (i : Fin k) : ℤ := P.mid i + P.dir i * (P.depth i : ℤ)

def q0.seg (i : Fin k) : Finset ℤ := Icc (P.mid i-5) (P.mid i+5)

def q0.arc (i : Fin k) : Finset ℤ := Icc (min (P.mid i) (P.q40 i)) (max (P.mid i) (P.q40 i))

def q0.Far (i j : Fin k) : Prop :=
  (P.mid i + 13 ≤ P.mid j ∧ P.mid j + 13 ≤ P.mid i + (L : ℤ)) ∨
  (P.mid j + 13 ≤ P.mid i ∧ P.mid i + 13 ≤ P.mid j + (L : ℤ))

instance q0.decFar (i j : Fin k) : Decidable (P.Far i j) := by unfold q0.Far; infer_instance

lemma q0.q30 {i j : Fin k} (hij : i.val < j.val) :
    P.mid i + 11 ≤ P.mid j ∧ P.mid j + 11 ≤ P.mid i + (L : ℤ) := by
  have hloi := P.lower i
  have hloj := P.lower j
  have hupi := P.upper i
  have hupj := P.upper j
  have hL := P.fits
  have hj := j.isLt
  omega

lemma q0.q96 {i : Fin k} {a : ℤ} (ha : a ∈ P.seg i) :
    0 ≤ a ∧ a < (L : ℤ) := by
  have hi := i.isLt
  have hL := P.fits
  have h0 := P.lower i
  have h1 := P.upper i
  simp only [q0.seg, mem_Icc] at ha
  omega

lemma q0.q121 (i : Fin k) : P.mid i ∈ P.seg i := by
  simp [q0.seg]

lemma q0.q67 (i : Fin k) : P.arc i ⊆ P.seg i := by
  have hb := (P.depth_bounds i).2
  rcases P.dir_eq i with hs | hs <;>
    intro a ha <;> simp only [q0.arc, q0.q40, hs, one_mul, neg_mul, mem_Icc,
      le_min_iff, min_le_iff, le_max_iff, max_le_iff, q0.seg] at ha ⊢ <;> omega

lemma q0.q41 {i j : Fin k} {a b : ℤ}
    (ha : a ∈ P.seg i) (hb : b ∈ P.seg j) (he : C.q2 a = C.q2 b) : i = j ∧ a = b := by
  have hra := P.q96 ha
  have hrb := P.q96 hb
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (C.q105 h (by omega) he)
    · exact h
    · exact False.elim (C.q105 h (by omega) he.symm)
  refine ⟨?_,hab⟩
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs := (P.q30 h).1
    simp only [q0.seg, mem_Icc] at ha hb
    omega
  · exact Fin.ext h
  · have hs := (P.q30 h).1
    simp only [q0.seg, mem_Icc] at ha hb
    omega

lemma q0.q46 {i j : Fin k} (he : P.N i = P.N j)
    (hf : P.label i = P.label j) : i = j := by
  dsimp only [q0.N] at he
  rw [hf, q38] at he
  exact (P.q41 (P.q121 i) (P.q121 j) he).1

lemma q0.q98 {i j : Fin k} (h : P.Far i j)
    {a b : ℤ} (ha : P.mid i-5 ≤ a ∧ a ≤ P.mid i+5)
    (hb : P.mid j-6 ≤ b ∧ b ≤ P.mid j+6) :
    ¬ (SnakeInBox.Hypercube n).Adj (C.q2 a) (C.q2 b) := by
  rcases h with h | h
  · exact C.q33 (by omega) (by omega)
  · intro he
    exact C.q33 (a := b) (b := a) (by omega) (by omega) he.symm

lemma q0.q123 {i j : Fin k} (hne : i ≠ j) (hN : P.N i = P.N j) :
    P.label j ≠ P.label i ∧
      P.label j ≠ C.q9 (P.mid i-1) ∧ P.label j ≠ C.q9 (P.mid i) := by
  refine ⟨fun he => hne (P.q46 hN he.symm), ?_⟩
  have hflip : q1 (q1 (C.q2 (P.mid i)) (P.label j)) (P.label i) =
      C.q2 (P.mid j) := by
    rw [q23, ← q0.N, hN, q0.N, q11]
  have hn (a : ℤ) (ha : P.mid i - 1 ≤ a ∧ a ≤ P.mid i+1) :
      ¬ (SnakeInBox.Hypercube n).Adj (C.q2 a) (C.q2 (P.mid j)) := by
    rcases lt_or_gt_of_ne (fun h : i.val=j.val => hne (Fin.ext h)) with h | h
    · have hs := P.q30 h
      exact C.q33 (by omega) (by omega)
    · have hs := P.q30 h
      intro hh
      exact C.q33 (a := P.mid j) (b := a) (by omega) (by omega) hh.symm
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · exact hn (P.mid i-1) (by omega) (q18.mpr ⟨P.label i, by simpa only [hl, C.q48] using hflip⟩)
  · exact hn (P.mid i+1) (by omega) (q18.mpr ⟨P.label i, by simpa only [hl, C.q20] using hflip⟩)

end CoilBound

/- Counting same-neighbor pairs whose two short translations remain q3 the cycle. -/

namespace CoilBound

open Finset
open scoped BigOperators

variable {n L k : ℕ} {C : q4 n L} (P : q0 C k)

abbrev q6 (k : ℕ) := Fin k × Fin k

noncomputable def q0.q26 (i : Fin k) : Finset (Fin n) :=
  {P.label i, C.q9 (P.mid i-1), C.q9 (P.mid i)}

lemma q0.q72 (i : Fin k) : (P.q26 i).card = 3 := by
  have hh := (C.q25 (P.mid i) (P.label i)).mp (P.external i)
  have hne : C.q9 (P.mid i-1) ≠ C.q9 (P.mid i) := by
    simpa only [sub_add_cancel] using C.q27 (P.mid i-1)
  simp [q0.q26, hh.1, hh.2, hne]

noncomputable def q0.q74 (i : Fin k) : Finset (Fin n) :=
  (Icc (P.mid i-6) (P.mid i+5)).image C.q9

noncomputable def q0.q61 (i : Fin k) : Finset (Fin n) :=
  (Icc (min (P.mid i) (P.q40 i)-1) (max (P.mid i) (P.q40 i))).image C.q9

lemma q0.q113 (i : Fin k) : P.q26 i ⊆ P.q74 i := by
  have hd := P.depth_bounds i
  rcases P.dir_eq i with hs | hs <;>
    intro a ha <;> simp only [q0.q26, mem_insert, mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl
  · have he := P.hit i
    simp only [hs,one_mul] at he
    have hh : P.label i = C.q9 (P.mid i + (P.depth i : ℤ)) := by
      apply q28.mp
      rw [C.q20, he]
      congr 1
      ring
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),hh.symm⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · have he := P.hit i
    simp only [hs,neg_mul,one_mul] at he
    have hh : P.label i = C.q9 (P.mid i - (P.depth i : ℤ) - 1) := by
      have hidx : P.mid i - (P.depth i : ℤ) = P.mid i + -(P.depth i : ℤ) := by ring
      rw [hidx]
      apply q28.mp
      rw [C.q48, he]
      congr 1
      ring
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),hh.symm⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩

lemma q0.q110 (i : Fin k) : P.q26 i ⊆ P.q61 i := by
  have hd := P.depth_bounds i
  rcases P.dir_eq i with hs | hs <;>
    intro a ha <;> simp only [q0.q26, mem_insert, mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl
  · have he := P.hit i
    simp only [hs,one_mul] at he
    have hh : P.label i = C.q9 (P.mid i + (P.depth i : ℤ)) := by
      apply q28.mp
      rw [C.q20, he]
      congr 1
      ring
    refine mem_image.mpr ⟨_,?_,hh.symm⟩
    simp only [mem_Icc, q0.q40, hs, one_mul, min_le_iff, le_max_iff]
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q0.q40, hs, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + (P.depth i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q0.q40, hs, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + (P.depth i : ℤ))
    omega
  · have he := P.hit i
    simp only [hs,neg_mul,one_mul] at he
    have hh : P.label i = C.q9 (P.mid i + -(P.depth i : ℤ) - 1) := by
      apply q28.mp
      rw [C.q48, he]
      congr 1
      ring
    refine mem_image.mpr ⟨_,?_,hh.symm⟩
    simp only [mem_Icc, q0.q40, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_right (P.mid i) (P.mid i + -(P.depth i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q0.q40, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + -(P.depth i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q0.q40, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + -(P.depth i : ℤ))
    omega

noncomputable def q0.q55 (i : Fin k) : Finset (Fin n) := P.q74 i \ P.q26 i

noncomputable def q0.q42 (i : Fin k) : Finset (Fin n) := P.q61 i \ P.q26 i

lemma q0.q125 (i : Fin k) : (P.q55 i).card ≤ 9 := by
  rw [q0.q55, card_sdiff_of_subset (P.q113 i), P.q72]
  have hh := card_image_le (s := Icc (P.mid i-6) (P.mid i+5)) (f := C.q9)
  rw [Int.card_Icc] at hh
  change (P.q74 i).card ≤ _ at hh
  omega

lemma q0.q115 (i : Fin k) : (P.q42 i).card ≤ 4 := by
  rw [q0.q42, card_sdiff_of_subset (P.q110 i), P.q72]
  have hh := card_image_le
    (s := Icc (min (P.mid i) (P.q40 i)-1) (max (P.mid i) (P.q40 i))) (f := C.q9)
  change (P.q61 i).card ≤ _ at hh
  rw [Int.card_Icc] at hh
  have hd := (P.depth_bounds i).2
  rcases P.dir_eq i with hs | hs
  · have hle : P.mid i ≤ P.q40 i := by simp [q0.q40,hs]
    rw [min_eq_left hle, max_eq_right hle,q0.q40,hs,one_mul] at hh
    omega
  · have hle : P.q40 i ≤ P.mid i := by simp [q0.q40,hs]
    rw [min_eq_right hle, max_eq_left hle,q0.q40,hs,neg_mul,one_mul] at hh
    omega

lemma q0.q52 {i j : Fin k} (hne : i ≠ j) (hN : P.N i = P.N j) :
    P.label j ∉ P.q26 i := by
  obtain ⟨h1,h2,h3⟩ := P.q123 hne hN
  simp [q0.q26,h1,h2,h3]

def q0.q93 (i j : Fin k) : Prop :=
  P.N i = P.N j ∧ i ≠ j ∧ P.Far i j ∧ P.label j ∉ P.q55 i ∧ P.label i ∉ P.q42 j

noncomputable instance q0.decGood (i j : Fin k) : Decidable (P.q93 i j) := by unfold q0.q93; infer_instance

noncomputable def q0.q22 : Finset (q6 k) :=
  (univ ×ˢ univ).filter fun q => P.q93 q.1 q.2

def q0.q32 : Finset (q6 k) :=
  (univ ×ˢ univ).filter fun q => P.N q.1 = P.N q.2

def q0.q5 : Finset (q15 n) := univ.image P.N

lemma q0.q79 {i j : Fin k} (h : P.q93 i j) {a : ℤ}
    (ha : a ∈ P.seg i) : q1 (C.q2 a) (P.label j) ∈ C.q3 := by
  rcases h with ⟨hN,hne,_,hb,_⟩
  by_contra hh
  apply hb
  refine mem_sdiff.mpr ⟨?_,P.q52 hne hN⟩
  simp only [q0.seg,mem_Icc] at ha
  by_cases he : P.label j = C.q9 (a-1)
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he.symm⟩
  · have he' : P.label j = C.q9 a := by
      by_contra hh'
      exact hh ((C.q25 a (P.label j)).mpr ⟨he,hh'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he'.symm⟩

lemma q0.q73 {i j : Fin k} (h : P.q93 i j) {a : ℤ}
    (ha : a ∈ P.arc j) : q1 (C.q2 a) (P.label i) ∈ C.q3 := by
  rcases h with ⟨hN,hne,_,_,hb⟩
  by_contra hh
  apply hb
  refine mem_sdiff.mpr ⟨?_,P.q52 hne.symm hN.symm⟩
  simp only [q0.arc,mem_Icc] at ha
  by_cases he : P.label i = C.q9 (a-1)
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he.symm⟩
  · have he' : P.label i = C.q9 a := by
      by_contra hh'
      exact hh ((C.q25 a (P.label i)).mpr ⟨he,hh'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he'.symm⟩

lemma q0.q130 : n * P.q5.card ≤ 4 * C.q14 := by
  have hm : P.q5 ⊆ C.q3 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact P.external i
  calc
    n * P.q5.card = ∑ _v ∈ P.q5, n := by simp [mul_comm]
    _ ≤ ∑ v ∈ P.q5, 4*C.q8 v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact P.high i
    _ ≤ ∑ v ∈ C.q3, 4*C.q8 v := sum_le_sum_of_subset hm
    _ = _ := by rw [q4.q14, mul_sum]

lemma q0.q97 : k*k ≤ P.q5.card * P.q32.card := by
  let f (v : q15 n) := ((univ : Finset (Fin k)).filter fun i => P.N i = v).card
  have hf : ∀ i ∈ (univ : Finset (Fin k)), P.N i ∈ P.q5 :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have hc : (∑ v ∈ P.q5, f v) = k := by
    rw [show (∑ v ∈ P.q5, f v) = _ from
      sum_card_fiberwise_eq_card_filter univ P.q5 P.N]
    simp [hf]
  have hsq : (∑ v ∈ P.q5, f v ^ 2) = P.q32.card := by
    rw [q0.q32, q17 (univ : Finset (Fin k)) univ
      (fun i j => P.N i = P.N j)]
    have hr : (∑ i : Fin k, ({j : Fin k | P.N i = P.N j} : Finset (Fin k)).card) =
        ∑ i : Fin k, f (P.N i) := by simp [f,eq_comm]
    rw [hr, ← sum_fiberwise_of_maps_to hf (fun i => f (P.N i))]
    apply sum_congr rfl
    intro v hv
    rw [pow_two, ← sum_const_nat]
    intro i hi
    rw [(mem_filter.mp hi).2]
  have h := sq_sum_le_card_mul_sum_sq (s := P.q5) (f := f)
  rw [hc,hsq] at h
  simpa only [Nat.cast_id,pow_two] using h

def q0.cw (i j : Fin k) : ℤ := (P.mid j-P.mid i) % (L : ℤ)

lemma q0.q87 {i j : Fin k} (h : i.val < j.val) :
    P.cw i j = P.mid j-P.mid i := by
  have hs := P.q30 h
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma q0.q88 {i j : Fin k} (h : j.val < i.val) :
    P.cw i j = (L : ℤ)+ (P.mid j-P.mid i) := by
  have hs := P.q30 h
  unfold q0.cw
  rw [← Int.add_emod_left (L : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]

lemma q0.q76 {i j : Fin k} (h : i ≠ j) :
    11 ≤ P.cw i j ∧ P.cw i j ≤ (L : ℤ)-11 := by
  rcases lt_or_gt_of_ne (fun e : i.val=j.val => h (Fin.ext e)) with hl | hl
  · rw [P.q87 hl]
    have hs := P.q30 hl
    omega
  · rw [P.q88 hl]
    have hs := P.q30 hl
    omega

lemma q0.q94 {i j : Fin k} (h : i ≠ j) :
    P.Far i j ↔ 13 ≤ P.cw i j ∧ P.cw i j ≤ (L : ℤ)-13 := by
  unfold q0.Far
  rcases lt_or_gt_of_ne (fun e : i.val=j.val => h (Fin.ext e)) with hl | hl
  · rw [P.q87 hl]
    have hs := P.q30 hl
    omega
  · rw [P.q88 hl]
    have hs := P.q30 hl
    omega

lemma q0.q132 (i j l : Fin k) :
    P.cw i l - P.cw i j ≡ P.mid l - P.mid j [ZMOD (L : ℤ)] := by
  have h := (Int.mod_modEq (P.mid l-P.mid i) (L : ℤ)).sub
    (Int.mod_modEq (P.mid j-P.mid i) (L : ℤ))
  unfold q0.cw
  rw [show P.mid l - P.mid j = (P.mid l - P.mid i) - (P.mid j - P.mid i) by ring]
  exact h

lemma q0.q119 {i j l : Fin k} (hjl : j ≠ l) :
    ¬ (P.cw i j-1 ≤ P.cw i l ∧ P.cw i l ≤ P.cw i j+1) := by
  intro hh
  have hL : (3 : ℤ) ≤ L := by have := C.length_min; omega
  have hb := P.q76 hjl
  have he : (P.cw i l - P.cw i j) % (L : ℤ) = P.cw j l := P.q132 i j l
  by_cases hp : 0 ≤ P.cw i l - P.cw i j
  · rw [Int.emod_eq_of_lt hp (by omega)] at he
    omega
  · rw [← Int.add_emod_left (L : ℤ), Int.emod_eq_of_lt (by omega) (by omega)] at he
    omega

lemma q0.q134 (i : Fin k) :
    ((univ : Finset (Fin k)).filter fun j => i ≠ j ∧ ¬ P.Far i j).card ≤ 2 := by
  let F (j : Fin k) : Fin 2 := if P.cw i j ≤ 12 then 0 else 1
  suffices h : ((univ : Finset (Fin k)).filter fun j => i ≠ j ∧ ¬ P.Far i j).card ≤
      (univ : Finset (Fin 2)).card by simpa using h
  apply card_le_card_of_injOn F (fun _ _ => by simp)
  intro j hj l hl he
  simp only [mem_coe,mem_filter,mem_univ,true_and] at hj hl
  have hb := P.q76 hj.1
  have hb' := P.q76 hl.1
  have hf := hj.2
  have hf' := hl.2
  rw [P.q94 hj.1] at hf
  rw [P.q94 hl.1] at hf'
  by_contra hn
  apply P.q119 (i := i) hn
  dsimp only [F] at he
  split at he <;> split at he <;> first | contradiction | omega

lemma q0.q111 (t : Fin k → Finset (Fin n)) (c : ℕ)
    (hc : ∀ i, (t i).card ≤ c) :
    ((univ ×ˢ univ : Finset (q6 k)).filter fun q =>
      P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.label q.2 ∈ t q.1).card ≤ k*c := by
  rw [q17 (univ : Finset (Fin k)) univ
    (fun i j => P.N i = P.N j ∧ i ≠ j ∧ P.label j ∈ t i)]
  calc
    _ ≤ ∑ _i : Fin k, c := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (hc i)
      apply card_le_card_of_injOn P.label
      · intro j hj
        exact (mem_filter.mp hj).2.2.2
      · intro j hj l hl he
        exact P.q46 ((mem_filter.mp hj).2.1.symm.trans (mem_filter.mp hl).2.1) he
    _ = k*c := by simp

lemma q0.q129 (t : Fin k → Finset (Fin n)) (c : ℕ)
    (hc : ∀ i, (t i).card ≤ c) :
    ((univ ×ˢ univ : Finset (q6 k)).filter fun q =>
      P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.label q.1 ∈ t q.2).card ≤ k*c := by
  refine le_trans ?_ (P.q111 t c hc)
  apply card_le_card_of_injOn Prod.swap
  · intro q hq
    simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,Prod.fst_swap,Prod.snd_swap] at hq ⊢
    exact ⟨hq.1.symm,hq.2.1.symm,hq.2.2⟩
  · exact Prod.swap_injective.injOn

lemma q0.q131 :
    P.q32.card ≤ P.q22.card + 16*k := by
  let J : Finset (q6 k) := univ.image fun i : Fin k => (i,i)
  let K : Finset (q6 k) := (univ ×ˢ univ).filter fun q => q.1 ≠ q.2 ∧ ¬ P.Far q.1 q.2
  let A : Finset (q6 k) := (univ ×ˢ univ).filter fun q =>
    P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.label q.2 ∈ P.q55 q.1
  let B : Finset (q6 k) := (univ ×ˢ univ).filter fun q =>
    P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.label q.1 ∈ P.q42 q.2
  have hJ : J.card ≤ k := by
    unfold J
    simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := fun i => (i,i)))
  have hK : K.card ≤ k*2 := by
    unfold K
    rw [q17 (univ : Finset (Fin k)) univ (fun i j => i ≠ j ∧ ¬ P.Far i j)]
    calc
      _ ≤ ∑ _i : Fin k, 2 := sum_le_sum (fun i _ => P.q134 i)
      _ = _ := by simp
  have hA : A.card ≤ k*9 := P.q111 P.q55 9 P.q125
  have hB : B.card ≤ k*4 := P.q129 P.q42 4 P.q115
  have hcover : P.q32 ⊆ P.q22 ∪ J ∪ K ∪ A ∪ B := by
    rintro ⟨i,j⟩ hm
    have hN : P.N i = P.N j := (mem_filter.mp hm).2
    by_cases he : i = j
    · subst j
      exact mem_union_left B (mem_union_left A (mem_union_left K
        (mem_union_right P.q22 (mem_image.mpr ⟨i,mem_univ _,rfl⟩))))
    · by_cases hf : P.Far i j
      · by_cases ha : P.label j ∈ P.q55 i
        · exact mem_union_left B (mem_union_right _ (mem_filter.mpr ⟨by simp,⟨hN,he,ha⟩⟩))
        · by_cases hb : P.label i ∈ P.q42 j
          · exact mem_union_right _ (mem_filter.mpr ⟨by simp,⟨hN,he,hb⟩⟩)
          · exact mem_union_left B (mem_union_left A (mem_union_left K (mem_union_left J
              (mem_filter.mpr ⟨by simp,⟨hN,he,hf,ha,hb⟩⟩))))
      · exact mem_union_left B (mem_union_left A (mem_union_right _
          (mem_filter.mpr ⟨by simp,⟨he,hf⟩⟩)))
  have h0 := card_le_card hcover
  have h1 := card_union_le (P.q22 ∪ J ∪ K ∪ A) B
  have h2 := card_union_le (P.q22 ∪ J ∪ K) A
  have h3 := card_union_le (P.q22 ∪ J) K
  have h4 := card_union_le P.q22 J
  omega
end CoilBound

/- Two translated paths with the same origin yield a q91 after they diverge. -/

namespace CoilBound

open Finset SimpleGraph
open scoped BigOperators

variable {n L k : ℕ} {C : q4 n L} (P : q0 C k)

structure q69 (s : Finset (q15 n)) where
  vertex : Fin 4 ↪ q15 n
  in_set : ∀ a, vertex a ∈ s
  adj : ∀ a : Fin 3, (SnakeInBox.Hypercube n).Adj (vertex 0) (vertex a.succ)

lemma q100 {s : Finset (q15 n)} {u v w x : q15 n}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (hx : x ∈ s)
    (h₁ : (SnakeInBox.Hypercube n).Adj u v) (h₂ : (SnakeInBox.Hypercube n).Adj u w)
    (h₃ : (SnakeInBox.Hypercube n).Adj u x)
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) : Nonempty (q69 s) := by
  let f : Fin 4 → q15 n := ![u,v,w,x]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f,h₁.ne,h₂.ne,h₃.ne,
      h₁.ne.symm,h₂.ne.symm,h₃.ne.symm,hvw,hvx,hwx,hvw.symm,hvx.symm,hwx.symm]
  refine ⟨⟨⟨f,hinj⟩,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp_all [f]
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

def q0.q106 (i j : Fin k) : Finset (q15 n) :=
  ((P.seg i).image fun a => q1 (C.q2 a) (P.label j)) ∪
  ((P.arc j).image fun a => q1 (C.q2 a) (P.label i))

lemma q0.q120 {i j : Fin k} (h : P.q93 i j) :
    P.q106 i j ⊆ C.q3 := by
  intro v hv
  rcases mem_union.mp hv with hleft | hright
  · obtain ⟨a,ha,he⟩ := mem_image.mp hleft
    rw [← he]
    exact P.q79 h ha
  · obtain ⟨b,hb,he⟩ := mem_image.mp hright
    rw [← he]
    exact P.q73 h hb

lemma q0.q43 (i : Fin k) {r : ℤ} (h : -5 ≤ r ∧ r ≤ 5) :
    P.mid i + r ∈ P.seg i := by
  simp only [q0.seg,mem_Icc]
  omega

lemma q0.q37 (i : Fin k) {r : ℕ} (hr : r ≤ P.depth i) :
    P.mid i + P.dir i*(r:ℤ) ∈ P.arc i := by
  rcases P.dir_eq i with hs | hs <;>
    simp only [q0.arc,q0.q40,hs,one_mul,neg_mul,mem_Icc,min_le_iff,le_max_iff]
  all_goals omega

lemma q4.q112 (x y s : ℤ) (hs : s = 1 ∨ s = -1) (he : y = x+s) :
    (SnakeInBox.Hypercube n).Adj (C.q2 x) (C.q2 y) := by
  subst y
  rcases hs with rfl | rfl
  · exact C.q68 x
  · have h := (C.q68 (x + -1)).symm
    simpa using h

set_option maxHeartbeats 800000 in
lemma q0.q118 {i j : Fin k} (h : P.q93 i j) :
    Nonempty (q69 (P.q106 i j)) := by
  let A (r : ℤ) := q1 (C.q2 (P.mid i+r)) (P.label j)
  let B (r : ℕ) := q1 (C.q2 (P.mid j+P.dir j*(r:ℤ))) (P.label i)
  let d := P.depth j
  have hd : 1 ≤ d ∧ d ≤ 5 := P.depth_bounds j
  have aMem (r : ℤ) (hr : -5 ≤ r ∧ r ≤ 5) : A r ∈ P.q106 i j :=
    mem_union_left _ (mem_image.mpr ⟨_,P.q43 i hr,rfl⟩)
  have bMem (r : ℕ) (hr : r ≤ d) : B r ∈ P.q106 i j :=
    mem_union_right _ (mem_image.mpr ⟨_,P.q37 j hr,rfl⟩)
  have aInj {r s : ℤ} (hr : -5 ≤ r ∧ r ≤ 5) (hs : -5 ≤ s ∧ s ≤ 5)
      (he : A r = A s) : r = s := by
    change q1 (C.q2 (P.mid i+r)) (P.label j) =
      q1 (C.q2 (P.mid i+s)) (P.label j) at he
    have ht := (P.q41 (P.q43 i hr) (P.q43 i hs) (q38.mp he)).2
    omega
  have bInj {r t : ℕ} (hr : r ≤ d) (ht : t ≤ d) (he : B r = B t) : r=t := by
    change q1 (C.q2 (P.mid j+P.dir j*(r:ℤ))) (P.label i) =
      q1 (C.q2 (P.mid j+P.dir j*(t:ℤ))) (P.label i) at he
    have hup := (P.q41 (P.q67 j (P.q37 j hr))
      (P.q67 j (P.q37 j ht)) (q38.mp he)).2
    rcases P.dir_eq j with hs | hs <;> simp only [hs,one_mul,neg_mul] at hup <;> omega
  have aAdj (r s : ℤ) (hs : s = 1 ∨ s = -1) :
      (SnakeInBox.Hypercube n).Adj (A r) (A (r+s)) :=
    (q57 (P.label j)).mpr (C.q112 _ _ _ hs (by ring))
  have bAdj (r : ℕ) : (SnakeInBox.Hypercube n).Adj (B r) (B (r+1)) := by
    apply (q57 (P.label i)).mpr
    apply C.q112 _ _ _ (P.dir_eq j)
    push_cast
    ring
  have hcenter : B 0 = A 0 := by
    have hN := h.1
    simp only [A,B,Nat.cast_zero,mul_zero,add_zero]
    have e := congrArg (fun v => q1 (q1 v (P.label j)) (P.label i)) hN
    dsimp only [q0.N] at e
    rw [q23 (q1 (C.q2 (P.mid i)) (P.label i)) (P.label j) (P.label i),
      q11, q11] at e
    exact e.symm
  have hEnds (s : ℤ) (hs : s = 1 ∨ s = -1) : B d ≠ A (s * (d:ℤ)) := by
    intro he
    have hA : P.mid i-5 ≤ P.mid i+s*(d:ℤ) ∧ P.mid i+s*(d:ℤ) ≤ P.mid i+5 := by
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    have hB : P.mid j-6 ≤ P.mid j+P.dir j*((d:ℤ)+1) ∧
        P.mid j+P.dir j*((d:ℤ)+1) ≤ P.mid j+6 := by
      rcases P.dir_eq j with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    apply P.q98 h.2.2.1 hA hB
    apply q18.mpr
    refine ⟨P.label i,?_⟩
    have hp := congrArg (fun v => q1 (q1 v (P.label j)) (P.label i)) he
    simp only [A,B] at hp
    rw [q23 (q1 (C.q2 (P.mid j + P.dir j * (d : ℤ))) (P.label i))
      (P.label j) (P.label i), q11, q11] at hp
    exact hp.symm.trans (P.hit j)
  have branch (s : ℤ) (hs : s = 1 ∨ s = -1) (hfirst : B 1 = A s) :
      Nonempty (q69 (P.q106 i j)) := by
    let Q (r : ℕ) := A (s*(r:ℤ))
    have hex : ∃ r : ℕ, r ≤ d ∧ B r ≠ Q r := ⟨d,le_rfl,hEnds s hs⟩
    let r := Nat.find hex
    have hbound : r ≤ d := (Nat.find_spec hex).1
    have hsplit : B r ≠ Q r := (Nat.find_spec hex).2
    have hmin (t : ℕ) (ht : t < r) : B t = Q t := by
      by_contra he
      exact (not_lt_of_ge (Nat.find_min' hex ⟨le_trans ht.le hbound,he⟩)) ht
    have htwo : 2 ≤ r := by
      by_contra! ht
      have hcases : r=0 ∨ r=1 := by omega
      rcases hcases with he | he
      · rw [he] at hsplit
        exact hsplit (by simpa [Q] using hcenter)
      · rw [he] at hsplit
        exact hsplit (by simpa [Q] using hfirst)
    have hsmall (t : ℕ) (ht : t ≤ d) : -5 ≤ s*(t:ℤ) ∧ s*(t:ℤ) ≤ 5 := by
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    have hQAdj (t : ℕ) :
        (SnakeInBox.Hypercube n).Adj (Q t) (Q (t+1)) := by
      unfold Q
      rw [show s * (↑(t+1) : ℤ) = s * (t:ℤ) + s by push_cast; ring]
      exact aAdj _ _ hs
    have hr1 : r-1+1=r := by omega
    have hr2 : r-2+1=r-1 := by omega
    have hQ₁ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (Q (r-2)) := by
      have e := hQAdj (r-2)
      rw [hr2] at e
      exact e.symm
    have hQ₂ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (Q r) := by
      have e := hQAdj (r-1)
      rwa [hr1] at e
    have hQ₃ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (B r) := by
      have e := bAdj (r-1)
      rwa [hr1,hmin (r-1) (by omega)] at e
    refine q100 (aMem _ (hsmall _ (by omega))) (aMem _ (hsmall _ (by omega)))
      (aMem _ (hsmall _ hbound)) (bMem _ hbound) hQ₁ hQ₂ hQ₃ ?_ ?_ (Ne.symm hsplit)
    · intro e
      have eq := aInj (hsmall (r-2) (by omega)) (hsmall r hbound) e
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] at eq <;> omega
    · intro e
      have h := bInj (r := r-2) (t := r) (by omega) hbound
        ((hmin (r-2) (by omega)).trans e)
      omega
  by_cases he : B 1 = A 1
  · exact branch 1 (Or.inl rfl) he
  by_cases hf : B 1 = A (-1)
  · exact branch (-1) (Or.inr rfl) hf
  have hB₁ : (SnakeInBox.Hypercube n).Adj (A 0) (B 1) := by
    rw [← hcenter]
    exact bAdj 0
  exact q100 (aMem 0 (by norm_num)) (aMem 1 (by norm_num))
    (aMem (-1) (by norm_num)) (bMem 1 hd.1) (aAdj 0 1 (Or.inl rfl))
    (aAdj 0 (-1) (Or.inr rfl)) hB₁
    (fun e => by have h := aInj (r := 1) (s := -1) (by norm_num) (by norm_num) e; omega)
    (Ne.symm he) (Ne.symm hf)

end CoilBound

/- The scalar inequalities converting the exterior q8 estimate to the coil bound. -/

namespace CoilBound

open Filter SimpleGraph
open scoped BigOperators

lemma q70 {n k m D : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hm : 0 < m)
    (hD : 0 ≤ D) (h₁ : n*m ≤ 4*D) (h₂ : (2/3:ℝ)*(k*k-16*k*m) ≤ D*m) :
    k * (Real.sqrt n / Real.sqrt 6 - 6) ≤ D := by
  let a := k/m
  let t := D/k
  have ha : 0 < a := div_pos hk hm
  have ht : 0 ≤ t := div_nonneg hD hk.le
  have ham : a*m = k := div_mul_cancel₀ k hm.ne'
  have htk : t*k = D := div_mul_cancel₀ D hk.ne'
  have h₃ : n ≤ 4*a*t := by
    apply le_of_mul_le_mul_right _ hm
    calc
      n*m ≤ 4*D := h₁
      _ = (4*a*t)*m := by linear_combination -4*t*ham - 4*htk
  have h₄ : a ≤ (3/2:ℝ)*t+16 := by
    apply le_of_mul_le_mul_right _ (mul_pos hk hm)
    nlinarith only [h₂, congrArg (k * ·) ham, congrArg (m * ·) htk]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*t by positivity)
  have h₆ : n ≤ 6*(t+6)^2 := by nlinarith only [h₃,h₅,ht]
  have hsix : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt n / Real.sqrt 6)^2 = n/6 := by
    rw [div_pow, Real.sq_sqrt hn, Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have hf : Real.sqrt n / Real.sqrt 6 ≤ t+6 := by
    by_contra! h
    have hz : 0 < (Real.sqrt n / Real.sqrt 6 - (t+6)) *
        (Real.sqrt n / Real.sqrt 6 + (t+6)) := mul_pos (sub_pos.mpr h) (by positivity)
    nlinarith only [h₆,hsq,hz]
  calc
    k * (Real.sqrt n / Real.sqrt 6 - 6) ≤ k*t := by gcongr <;> linarith
    _ = D := by simpa only [mul_comm] using htk

variable {n L : ℕ} (C : q4 n L)

lemma q4.q84 (hn : 2 ≤ n) :
    (L : ℝ)*((n : ℝ)-1) + (C.q14 : ℝ)/2 = 2^(n-1)*(n : ℝ) := by
  have hp : 2^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [pow_succ]
  have he := C.q82
  rw [hp] at he
  have heR := congrArg (fun a : ℕ => (a : ℝ)) he
  push_cast [Nat.cast_sub hn] at heR
  linarith only [heR]

noncomputable def q16 (n : ℕ) : ℝ :=
  1 + 2 ^ (n-1) * (6*(n:ℝ)) / (6*n + 1/(6*Real.sqrt 6)*Real.sqrt n - 7)

lemma q80 {n L D : ℕ} (hn : 2 ≤ n)
    (hidentity : (L : ℝ)*((n : ℝ)-1) + (D : ℝ)/2 = 2^(n-1)*(n : ℝ))
    (hdeficit : 0 ≤ Real.sqrt (n : ℝ)/Real.sqrt 6 - 6 →
      ((L/18 : ℕ) : ℝ)*(Real.sqrt (n : ℝ)/Real.sqrt 6 - 6) ≤ D) : (L : ℝ) ≤ q16 n := by
  let α := (Real.sqrt (n : ℝ) / Real.sqrt 6 - 6)/36
  let b := (n : ℝ) - 1 + α
  have hsix : 0 < Real.sqrt 6 := by positivity
  have hsix₂ : 1 ≤ Real.sqrt 6 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
    nlinarith
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : Real.sqrt (n : ℝ) ≤ n := by
    have ht := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)
    have h₂ : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hN, sq_nonneg ((n:ℝ)-1)]
    by_contra! h
    have hz := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (n : ℝ) + (n : ℝ) by positivity)
    nlinarith only [ht, h₂, hz]
  have hab : 16*α ≤ (n : ℝ)-1 := by
    have hdiv : Real.sqrt (n : ℝ) / Real.sqrt 6 ≤ n := by
      calc
        Real.sqrt (n : ℝ) / Real.sqrt 6 ≤ Real.sqrt (n : ℝ) :=
          div_le_self (by positivity) hsix₂
        _ ≤ _ := hsn
    dsimp [α]
    linarith
  have hb : 0 < b := by
    have hd : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt 6 := by positivity
    dsimp [b,α]
    linarith
  have hlarge : (L : ℝ)*b ≤ 2^(n-1)*(n : ℝ) + b := by
    by_cases hα : 0 ≤ α
    · have hk : (L : ℝ) ≤ (18 : ℝ)*(↑(L/18) : ℝ)+17 := by
        exact_mod_cast (show L ≤ 18*(L/18)+17 by omega)
      have ha := mul_le_mul_of_nonneg_right hk hα
      have hd := hdeficit (by dsimp [α] at hα; linarith)
      have h17 : 17*α ≤ b := by dsimp [b]; linarith
      have hαeq : 36 * α = Real.sqrt (n : ℝ) / Real.sqrt 6 - 6 := by dsimp [α]; ring
      rw [← hαeq] at hd
      dsimp [b] at *
      nlinarith only [hidentity, ha, hd, h17]
    · have he : (L : ℝ)*α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hα)
      have hD : (0 : ℝ) ≤ (D : ℝ) := by positivity
      dsimp [b] at *
      nlinarith only [hidentity, he, hD, hb]
  have kout : (L : ℝ) ≤ 1 + 2^(n-1)*(n : ℝ)/b := by
    have hdiv : (L : ℝ)-1 ≤ 2^(n-1)*(n : ℝ)/b := (le_div_iff₀ hb).mpr (by linarith only [hlarge])
    linarith
  unfold q16
  have he : 6*n + 1/(6*Real.sqrt 6)*Real.sqrt n - 7 = 6*b := by
    dsimp [b, α]
    field_simp [hsix.ne']
    <;> ring
  rw [he]
  convert kout using 1
  field_simp [hb.ne']

lemma q109 (hn : 2 ≤ n) (h : ∀ {L : ℕ}, q4 n L → (L : ℝ) ≤ q16 n) :
    (SnakeInBox.LongestCoilInTheBox n : ℝ) ≤ q16 n := by
  unfold SnakeInBox.LongestCoilInTheBox SnakeInBox.LongestCoilInGraph
  let s := {k | ∃ S : (SnakeInBox.Hypercube n).Subgraph,
    SnakeInBox.IsCoilInGraphOfLength _ S k}
  change ((sSup s : ℕ) : ℝ) ≤ q16 n
  have hs0 : 0 ≤ q16 n := by
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 ≤ (1 / (6*Real.sqrt 6))*Real.sqrt n := by positivity
    have hh : 0 < 6*(n:ℝ) + 1/(6*Real.sqrt 6)*Real.sqrt n - 7 := by linarith
    unfold q16
    positivity
  have hbound : ∀ k ∈ s, (k : ℝ) ≤ q16 n := by
    rintro k ⟨S,hi,u,p,hc,rfl,rfl⟩
    obtain ⟨c⟩ := q90 p hc hi
    exact h c
  have hB : BddAbove s := ⟨⌊q16 n⌋₊,fun k hk => (Nat.le_floor_iff hs0).2 (hbound k hk)⟩
  by_cases he : s.Nonempty
  · exact hbound _ (Nat.sSup_mem he hB)
  · have hz : s = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    rw [hz, csSup_empty]
    change ((0 : ℕ) : ℝ) ≤ q16 n
    simpa only [Nat.cast_zero] using hs0

end CoilBound

/- Bounding the multiplicity of each translated vertex and summing its contribution. -/

namespace CoilBound

open Finset SimpleGraph
open scoped BigOperators

variable {n L k : ℕ} {C : q4 n L} (P : q0 C k)

abbrev q0.q81 := {q : q6 k // q ∈ P.q22}

abbrev q0.q13 := P.q81 × Fin 4

lemma q0.q47 (q : P.q81) : P.q93 q.1.1 q.1.2 :=
  (mem_filter.mp q.2).2

noncomputable def q0.q91 (q : P.q81) : q69 (P.q106 q.1.1 q.1.2) :=
  Classical.choice (P.q118 (P.q47 q))

noncomputable def q0.q21 (r : P.q13) : q15 n :=
  (P.q91 r.1).vertex r.2

lemma q0.q107 (r : P.q13) : P.q21 r ∈ C.q3 :=
  P.q120 (P.q47 r.1) ((P.q91 r.1).in_set r.2)

def q6.q50 (q : q6 k) (b : Bool) : Fin k := if b then q.1 else q.2

def q6.q53 (q : q6 k) (b : Bool) : Fin k := if b then q.2 else q.1

lemma q0.q36 (r : P.q13) :
    ∃ b : Bool, ∃ a ∈ P.seg (q6.q50 r.1.1 b),
      q1 (P.q21 r) (P.label (q6.q53 r.1.1 b)) = C.q2 a := by
  have hv := (P.q91 r.1).in_set r.2
  rcases mem_union.mp hv with h | h
  · obtain ⟨a, ha, he⟩ := mem_image.mp h
    refine ⟨true,a,ha,?_⟩
    change q1 (P.q21 r) (P.label r.1.1.2) = C.q2 a
    rw [← show q1 (C.q2 a) (P.label r.1.1.2) = P.q21 r from he, q11]
  · obtain ⟨a, ha, he⟩ := mem_image.mp h
    refine ⟨false,a,P.q67 _ ha,?_⟩
    change q1 (P.q21 r) (P.label r.1.1.1) = C.q2 a
    rw [← show q1 (C.q2 a) (P.label r.1.1.1) = P.q21 r from he, q11]

noncomputable def q0.q60 (r : P.q13) : Bool :=
  Classical.choose (P.q36 r)

noncomputable def q0.q62 (r : P.q13) : ℤ :=
  Classical.choose (Classical.choose_spec (P.q36 r))

noncomputable def q0.q85 (r : P.q13) : Fin n :=
  P.label (q6.q53 r.1.1 (P.q60 r))

lemma q0.q78 (r : P.q13) :
    P.q62 r ∈ P.seg (q6.q50 r.1.1 (P.q60 r)) :=
  (Classical.choose_spec (Classical.choose_spec (P.q36 r))).1

lemma q0.q49 (r : P.q13) :
    q1 (P.q21 r) (P.q85 r) = C.q2 (P.q62 r) :=
  (Classical.choose_spec (Classical.choose_spec (P.q36 r))).2

def q4.q24 (C : q4 n L) (v : q15 n) : Finset (Fin n) :=
  univ.filter fun a => q1 v a ∈ C.q12

lemma q4.q56 (C : q4 n L) (v : q15 n) :
    (C.q24 v).card = n - C.q8 v := by
  have h : (C.q24 v).card + C.q8 v = n := by
    simpa [q4.q24,q4.q8] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun a => q1 v a ∈ C.q12))
  omega

lemma q0.q58 (r : P.q13) :
    P.q85 r ∈ C.q24 (P.q21 r) := by
  simp only [q4.q24,mem_filter,mem_univ,true_and,P.q49,C.q101]

noncomputable def q0.q66 (v : q15 n) : Finset P.q13 := by
  classical
  exact univ.filter fun r => P.q21 r = v

lemma q0.q128 (v : q15 n) :
    (P.q66 v).card ≤ 2 * (n - C.q8 v) := by
  classical
  have h : (P.q66 v).card ≤ ((univ : Finset Bool) ×ˢ C.q24 v).card := by
    apply card_le_card_of_injOn (fun r => (P.q60 r,P.q85 r))
    · intro r hr
      have he : P.q21 r = v := (mem_filter.mp hr).2
      have hx := P.q58 r
      rw [he] at hx
      exact mem_product.mpr ⟨mem_univ _,hx⟩
    · rintro ⟨q,r⟩ hx ⟨q',r'⟩ hy he
      have ev : P.q21 (q,r) = P.q21 (q',r') :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      obtain ⟨eb,el⟩ := Prod.mk.inj he
      have ht : C.q2 (P.q62 (q,r)) = C.q2 (P.q62 (q',r')) := by
        rw [← P.q49,← P.q49,ev,el]
      have hs := (P.q41 (P.q78 (q,r)) (P.q78 (q',r')) ht).1
      have hN₁ : P.N (q6.q50 q.1 (P.q60 (q,r))) =
          P.N (q6.q53 q.1 (P.q60 (q,r))) := by
        cases P.q60 (q,r) <;> simp [q6.q50,q6.q53,(P.q47 q).1]
      have hN₂ : P.N (q6.q50 q'.1 (P.q60 (q',r'))) =
          P.N (q6.q53 q'.1 (P.q60 (q',r'))) := by
        cases P.q60 (q',r') <;> simp [q6.q50,q6.q53,(P.q47 q').1]
      have ho : q6.q53 q.1 (P.q60 (q,r)) = q6.q53 q'.1 (P.q60 (q',r')) :=
        P.q46 (hN₁.symm.trans ((congrArg P.N hs).trans hN₂)) el
      have hq : q = q' := by
        apply Subtype.ext
        rw [← eb] at hs ho
        cases hb : P.q60 (q,r)
        · simp [q6.q50,q6.q53,hb] at hs ho
          exact Prod.ext ho hs
        · simp [q6.q50,q6.q53,hb] at hs ho
          exact Prod.ext hs ho
      subst q'
      change (P.q91 q).vertex r = (P.q91 q).vertex r' at ev
      exact Prod.ext rfl ((P.q91 q).vertex.injective ev)
  simpa only [card_product,card_univ,Fintype.card_bool,C.q56] using h

noncomputable def q4.q35 (C : q4 n L) (v : q15 n) : ℝ :=
  (C.q8 v : ℝ) / (2 * ((n : ℝ) - (C.q8 v : ℝ)))

lemma q104 {n d : ℝ} (hn : 0 < n) (hd : d < n) :
    (8 : ℝ)/(9*n)*d - 1/18 ≤ d/(2*(n-d)) := by
  have hnd : 0 < n-d := sub_pos.mpr hd
  have hpos : 0 < 18*n*(n-d) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  field_simp
  nlinarith only [sq_nonneg (4*d-n)]

lemma q0.q126 (hn : 0 < n) (q : P.q81) :
    (2/3 : ℝ) ≤ ∑ r : Fin 4, C.q35 (P.q21 (q,r)) := by
  let s := P.q91 q
  let v (i : Fin 4) := s.vertex i
  have hd (r : Fin 4) : C.q8 (v r) < n := by
    have hm := P.q58 (q,r)
    have hpos := card_pos.mpr ⟨_,hm⟩
    rw [C.q56] at hpos
    change C.q8 (P.q21 (q,r)) < n
    omega
  have hsum : (n : ℝ) ≤ ∑ r : Fin 4, (C.q8 (v r) : ℝ) := by
    have he := C.q83 (s.adj 0) (s.adj 1) (s.adj 2)
      (fun h => by have := s.vertex.injective h; contradiction)
      (fun h => by have := s.vertex.injective h; contradiction)
      (fun h => by have := s.vertex.injective h; contradiction)
    norm_cast
    simpa only [v,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc,
      show (0:Fin 2).succ.succ = (1:Fin 3).succ from rfl,
      show (0:Fin 1).succ.succ.succ = (2:Fin 3).succ from rfl] using he
  let c : ℝ := (8:ℝ)/(9*(n:ℝ))
  calc
    (2/3 : ℝ) = c*(n:ℝ) - 4*(1/18) := by dsimp [c]; field_simp; norm_num
    _ ≤ c * (∑ r : Fin 4, (C.q8 (v r) : ℝ)) - 4*(1/18) := by
      gcongr
    _ = ∑ r : Fin 4, (c*(C.q8 (v r) : ℝ) - 1/18) := by
      rw [sum_sub_distrib,← mul_sum]
      simp
    _ ≤ ∑ r : Fin 4, C.q35 (P.q21 (q,r)) := by
      apply sum_le_sum
      intro r _
      exact q104 (by exact_mod_cast hn) (by have := hd r; exact_mod_cast this)

lemma q0.q117 (hn : 0 < n) :
    (2/3 : ℝ) * (P.q22.card : ℝ) ≤ (C.q14 : ℝ) := by
  classical
  have h₁ : (2/3 : ℝ) * (P.q22.card : ℝ) ≤
      ∑ r : P.q13, C.q35 (P.q21 r) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _q : P.q81, (2/3 : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun q _ => P.q126 hn q)
  refine h₁.trans ?_
  have hm : ∀ r ∈ (univ : Finset P.q13), P.q21 r ∈ C.q3 :=
    fun r _ => P.q107 r
  rw [← sum_fiberwise_of_maps_to hm (fun r => C.q35 (P.q21 r)), q4.q14, Nat.cast_sum]
  apply sum_le_sum
  intro v hv
  change (∑ r ∈ P.q66 v, C.q35 (P.q21 r)) ≤ _
  have he : (∑ r ∈ P.q66 v, C.q35 (P.q21 r)) =
      (P.q66 v).card * C.q35 v := by
    calc
      _ = (∑ _r ∈ P.q66 v, C.q35 v) := by
        apply sum_congr rfl
        intro r hr
        rw [(mem_filter.mp hr).2]
      _ = _ := by simp
  rw [he]
  have hd := C.q133 v
  have hcard : ((P.q66 v).card : ℝ) ≤ 2 * ((n : ℝ) - (C.q8 v : ℝ)) := by
    have hcast : ((P.q66 v).card : ℝ) ≤ 2 * (↑(n - C.q8 v) : ℝ) := by
      exact_mod_cast P.q128 v
    rwa [Nat.cast_sub hd] at hcast
  have hnn : 0 ≤ C.q35 v := by
    unfold q4.q35
    exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hd)))
  refine (mul_le_mul_of_nonneg_right hcard hnn).trans ?_
  unfold q4.q35
  by_cases h0 : (2 : ℝ)*((n:ℝ)-(C.q8 v:ℝ)) = 0
  · simp [h0]
  · rw [mul_div_cancel₀ _ h0]

lemma q4.q136 (C : q4 n L) (hn : 0 < n) :
    ((L/18 : ℕ) : ℝ)*(Real.sqrt (n : ℝ)/Real.sqrt 6 - 6) ≤ C.q14 := by
  by_cases hL : 18 ≤ L
  · obtain ⟨P⟩ := C.q122 (by omega : 9 ≤ L)
    have hk : 0 < L/18 := by omega
    have hm : 0 < P.q5.card := by
      let i : Fin (L/18) := ⟨0,hk⟩
      exact card_pos.mpr ⟨P.N i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hhigh : (n : ℝ)*(P.q5.card : ℝ) ≤ 4*(C.q14 : ℝ) := by
      exact_mod_cast P.q130
    have hpair : ((L/18 : ℕ) : ℝ)*((L/18 : ℕ) : ℝ) ≤
        (P.q5.card : ℝ)*(P.q32.card : ℝ) := by
      exact_mod_cast P.q97
    have hgood : (P.q32.card : ℝ) ≤ (P.q22.card : ℝ) + 16*((L/18 : ℕ) : ℝ) := by
      exact_mod_cast P.q131
    have hw := P.q117 hn
    have hh := mul_le_mul_of_nonneg_left hgood (show 0 ≤ (P.q5.card : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_right hw (show 0 ≤ (P.q5.card : ℝ) by positivity)
    apply q70 (by positivity) (by exact_mod_cast hk) (by exact_mod_cast hm)
      (by positivity) hhigh
    nlinarith only [hpair,hh,hh']
  · have hdiv : L/18=0 := by omega
    simp [hdiv]

end CoilBound

theorem snake_full : type_of% @SnakeInBox.coil_upper_bound := by
  intro n hn
  change (SnakeInBox.LongestCoilInTheBox n : ℝ) ≤ CoilBound.q16 n
  apply CoilBound.q109 hn
  intro L C
  exact CoilBound.q80 hn (C.q84 hn) (fun _ => C.q136 (by omega))


theorem OMA.solution : OMA.R_SnakeInBox_coil_upper_bound_R1.H2 := by
  intro n hn
  exact snake_full n (by omega)
