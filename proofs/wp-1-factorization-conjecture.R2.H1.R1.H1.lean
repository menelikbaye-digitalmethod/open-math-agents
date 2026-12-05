import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1

-- Step H1 of wp-1-factorization-conjecture.R2.H1.R1: the near-two-clique case (odd n).
-- Credit: @PandaWill
-- Proof: CONJD.md (Theorems C, D, T). Cross edges coloured first (Vizing, then classes of size
-- 1 and 3); each side absorbs the boundary by a detachment argument (Hall's theorem from integer
-- weights) after a greedy colouring of the touched vertices. Vizing's fan lemma is reused from
-- the R1.H1 proof (Chetwynd–Hilton).
-- ===== Hall =====

open Finset

namespace TwoClique

/-- Hall's theorem from a "fractional perfect matching" with integer weights: if every row of a
non-negative integer weight matrix sums to `R > 0`, every column sums to at most `R`, and weights are
supported on the allowed pairs, then there is an injective choice of allowed values. -/
theorem hall_of_weights {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → Finset κ) (w : ι → κ → ℕ) (R : ℕ) (hR : 0 < R)
    (hrow : ∀ i, ∑ γ, w i γ = R) (hcol : ∀ γ, ∑ i, w i γ ≤ R)
    (hsupp : ∀ i γ, 0 < w i γ → γ ∈ t i) :
    ∃ f : ι → κ, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp ?_
  intro s
  set N := s.biUnion t
  have h1 : s.card * R = ∑ i ∈ s, ∑ γ ∈ N, w i γ := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [one_mul, ← hrow i]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ => ?_
    by_contra hne
    exact hγ (Finset.mem_biUnion.2 ⟨i, hi, hsupp i γ (Nat.pos_of_ne_zero hne)⟩)
  have h2 : ∑ i ∈ s, ∑ γ ∈ N, w i γ ≤ N.card * R := by
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [one_mul]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (hcol γ)
  exact Nat.le_of_mul_le_mul_right (h1 ▸ h2) hR

end TwoClique
-- ===== Side =====

/-!
Side theorem, part 1: the detachment / completion lemma (CONJD.md Theorem C, sufficiency).
State: placed set `S`, a colouring `c` (meaningful on pairs inside `S`), prescription `P`.
-/

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- colours at `v` on edges to placed neighbours -/
def seen (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) (c : V → V → Fin n) (v : V) :
    Finset (Fin n) := (S.filter (fun w => F.Adj v w)).image (c v)

/-- colours `v` still has to receive -/
def need (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n)) (S : Finset V)
    (c : V → V → Fin n) (v : V) : Finset (Fin n) := (univ \ P v) \ seen F S c v

/-- number of placed vertices still needing `γ` -/
def acnt (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n)) (S : Finset V)
    (c : V → V → Fin n) (γ : Fin n) : ℕ := (S.filter (fun v => γ ∈ need F P S c v)).card

/-- number of unplaced vertices whose hole is `γ` -/
def pcnt (P : V → Finset (Fin n)) (S : Finset V) (γ : Fin n) : ℕ :=
  (Sᶜ.filter (fun u => P u = {γ})).card

structure Inv (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n)) (S : Finset V)
    (c : V → V → Fin n) : Prop where
  symm : ∀ x y, c x y = c y x
  proper : ∀ v ∈ S, ∀ w ∈ S, ∀ w' ∈ S, F.Adj v w → F.Adj v w' → c v w = c v w' → w = w'
  avoid : ∀ v ∈ S, ∀ w ∈ S, F.Adj v w → c v w ∉ P v
  uadj : ∀ u ∉ S, ∀ x, x ≠ u → F.Adj u x
  hole : ∀ u ∉ S, (P u).card = 1
  needcard : ∀ v ∈ S, (need F P S c v).card = Sᶜ.card
  bal : ∀ γ, acnt F P S c γ + pcnt P S γ ≤ Sᶜ.card
  par : ∀ γ, Even (Sᶜ.card - (acnt F P S c γ + pcnt P S γ))

/-- the holes of the unplaced vertices: total count -/
lemma sum_pcnt (P : V → Finset (Fin n)) (S : Finset V) (hh : ∀ u ∉ S, (P u).card = 1) :
    ∑ γ, pcnt P S γ = Sᶜ.card := by
  classical
  have key : ∀ u ∈ Sᶜ, ∃! γ : Fin n, P u = {γ} := by
    intro u hu
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hh u (Finset.mem_compl.1 hu))
    exact ⟨a, ha, fun b hb => by rw [ha] at hb; exact (Finset.singleton_inj.1 hb).symm⟩
  unfold pcnt
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨_, hu, _⟩; exact hu
    · intro hu; obtain ⟨γ, hγ, _⟩ := key u hu; exact ⟨γ, hu, hγ⟩
  · intro γ _ δ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_filter] at hu hu'
    exact hne (Finset.singleton_inj.1 (hu.2.symm.trans hu'.2))

/-- double counting the needs -/
lemma sum_acnt (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n)) (S : Finset V)
    (c : V → V → Fin n) : ∑ γ, acnt F P S c γ = ∑ v ∈ S, (need F P S c v).card := by
  unfold acnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext γ; simp

end TwoClique
-- ===== Place =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- place vertex `u`: its edges to the placed vertices get colours `g` -/
def upd (c : V → V → Fin n) (u : V) (g : V → Fin n) : V → V → Fin n :=
  fun x y => if x = u then g y else if y = u then g x else c x y

lemma upd_symm {c : V → V → Fin n} (hs : ∀ x y, c x y = c y x) (u : V) (g : V → Fin n) :
    ∀ x y, upd c u g x y = upd c u g y x := by
  intro x y
  unfold upd
  by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy, hs x y]

lemma upd_of_ne {c : V → V → Fin n} {u x y : V} {g : V → Fin n} (hx : x ≠ u) (hy : y ≠ u) :
    upd c u g x y = c x y := by
  simp [upd, hx, hy]

lemma upd_left (c : V → V → Fin n) (u y : V) (g : V → Fin n) : upd c u g u y = g y := by
  simp [upd]

lemma upd_right (c : V → V → Fin n) {u x : V} (g : V → Fin n) (hx : x ≠ u) :
    upd c u g x u = g x := by
  simp [upd, hx]

lemma seen_upd_of_mem (F : SimpleGraph V) [DecidableRel F.Adj] {S : Finset V} {c : V → V → Fin n}
    {u v : V} (g : V → Fin n) (hu : u ∉ S) (hv : v ∈ S) (hadj : F.Adj v u) :
    seen F (insert u S) (upd c u g) v = insert (g v) (seen F S c v) := by
  have hvu : v ≠ u := fun h => hu (h ▸ hv)
  unfold seen
  rw [Finset.filter_insert, if_pos hadj, Finset.image_insert, upd_right c g hvu]
  congr 1
  refine Finset.image_congr fun w hw => ?_
  have hwS : w ∈ S := (Finset.mem_filter.1 hw).1
  exact upd_of_ne hvu (fun h => hu (h ▸ hwS))

lemma seen_upd_self (F : SimpleGraph V) [DecidableRel F.Adj] {S : Finset V} {c : V → V → Fin n}
    {u : V} (g : V → Fin n) (hadj : ∀ w ∈ S, F.Adj u w) :
    seen F (insert u S) (upd c u g) u = S.image g := by
  unfold seen
  rw [Finset.filter_insert, if_neg (F.irrefl)]
  rw [Finset.filter_true_of_mem hadj]
  exact Finset.image_congr fun w _ => upd_left c u w g

lemma need_upd_of_mem (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} {u v : V} (g : V → Fin n) (hu : u ∉ S) (hv : v ∈ S)
    (hadj : F.Adj v u) :
    need F P (insert u S) (upd c u g) v = (need F P S c v).erase (g v) := by
  unfold need
  rw [seen_upd_of_mem F g hu hv hadj]
  ext γ; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

lemma need_upd_self (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} {u : V} (g : V → Fin n) (hadj : ∀ w ∈ S, F.Adj u w) :
    need F P (insert u S) (upd c u g) u = (univ \ P u) \ S.image g := by
  unfold need
  rw [seen_upd_self F g hadj]

/-- `Σ (k - x γ) = card * k - Σ x` when every `x γ ≤ k` -/
lemma sum_tsub_const {ι : Type*} [Fintype ι] (x : ι → ℕ) (k : ℕ) (h : ∀ i, x i ≤ k) :
    ∑ i, (k - x i) + ∑ i, x i = Fintype.card ι * k := by
  rw [← Finset.sum_add_distrib]
  simp_rw [fun i => Nat.sub_add_cancel (h i)]
  simp [Finset.card_univ]

end TwoClique
-- ===== Match =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Lemma 1.2 of CONJD.md: the slot matching exists.  Slots: placed vertices `v` (allowed: `need v`),
the hole slot `0` (allowed: colours that are some unplaced vertex's hole) and the group slots `j ≠ 0`
(allowed: colours with at least one "loop", i.e. `acnt + pcnt + 2 ≤ k`). -/
theorem exists_slot_matching (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    (S : Finset V) (c : V → V → Fin n) (hV : Fintype.card V = n) (hI : Inv F P S c)
    (hk : 0 < Sᶜ.card) :
    ∃ f : {v // v ∈ S} ⊕ Fin Sᶜ.card → Fin n, Function.Bijective f ∧
      (∀ v : {v // v ∈ S}, f (Sum.inl v) ∈ need F P S c v) ∧
      0 < pcnt P S (f (Sum.inr ⟨0, hk⟩)) ∧
      (∀ j : Fin Sᶜ.card, j ≠ ⟨0, hk⟩ →
        acnt F P S c (f (Sum.inr j)) + pcnt P S (f (Sum.inr j)) + 2 ≤ Sᶜ.card) := by
  classical
  set k := Sᶜ.card with hkdef
  have hn : n = S.card + k := by
    rw [hkdef, Finset.card_compl, hV]
    have : S.card ≤ n := hV ▸ Finset.card_le_univ S
    omega
  set a := acnt F P S c
  set p := pcnt P S
  have hap : ∀ γ, a γ + p γ ≤ k := hI.bal
  let e : ℕ := if 2 ≤ k then k - 1 else 1
  have he : 0 < e := by simp only [e]; split_ifs <;> omega
  let t : {v // v ∈ S} ⊕ Fin k → Finset (Fin n) := fun i => match i with
    | Sum.inl v => need F P S c v
    | Sum.inr j => if j = ⟨0, hk⟩ then univ.filter (fun γ => 0 < p γ)
        else univ.filter (fun γ => a γ + p γ + 2 ≤ k)
  let w : {v // v ∈ S} ⊕ Fin k → Fin n → ℕ := fun i γ => match i with
    | Sum.inl v => if γ ∈ need F P S c v then e else 0
    | Sum.inr j => if j = ⟨0, hk⟩ then e * p γ else k - (a γ + p γ)
  have hsa : ∑ γ, a γ = S.card * k := by
    rw [sum_acnt]
    rw [Finset.sum_congr rfl fun v hv => hI.needcard v hv, Finset.sum_const, smul_eq_mul]
  have hsp : ∑ γ, p γ = k := sum_pcnt P S hI.hole
  have hrow : ∀ i, ∑ γ, w i γ = e * k := by
    rintro (v | j)
    · simp only [w]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        hI.needcard v v.2, mul_comm]
    · by_cases hj : j = ⟨0, hk⟩
      · simp only [w, if_pos hj]
        rw [← Finset.mul_sum, hsp]
      · simp only [w, if_neg hj]
        have hk2 : 2 ≤ k := by
          by_contra h
          apply hj; ext; simp; omega
        have h1 := sum_tsub_const (fun γ => a γ + p γ) k hap
        rw [Finset.sum_add_distrib, hsa, hsp, Fintype.card_fin] at h1
        simp only [e, if_pos hk2]
        have h2 : n * k = S.card * k + k + (k - 1) * k := by
          rw [hn]
          obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [hk', Nat.add_sub_cancel]; ring
        linarith
  have hcol : ∀ γ, ∑ i, w i γ ≤ e * k := by
    intro γ
    rw [Fintype.sum_sum_type]
    have h1 : ∑ v : {v // v ∈ S}, w (Sum.inl v) γ = e * a γ := by
      simp only [w]
      rw [Finset.sum_coe_sort S (fun v => if γ ∈ need F P S c v then e else 0),
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    have h2 : ∑ j : Fin k, w (Sum.inr j) γ = e * p γ + (k - 1) * (k - (a γ + p γ)) := by
      simp only [w]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq',
        Finset.filter_ne', if_pos (Finset.mem_univ _), Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, smul_eq_mul, one_mul]
    rw [h1, h2]
    have := hap γ
    simp only [e]
    split_ifs with hk2
    · have h3 : (k - 1) * (a γ + p γ) + (k - 1) * (k - (a γ + p γ)) = (k - 1) * k := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' this]
      linarith [Nat.mul_add (k - 1) (a γ) (p γ)]
    · have hk1 : k = 1 := by omega
      rw [hk1] at this ⊢
      simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
      omega
  have hsupp : ∀ i γ, 0 < w i γ → γ ∈ t i := by
    rintro (v | j) γ hpos
    · simp only [w] at hpos
      simp only [t]
      by_contra h; simp [h] at hpos
    · by_cases hj : j = ⟨0, hk⟩
      · simp only [w, if_pos hj] at hpos
        simp only [t, if_pos hj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.pos_of_mul_pos_left hpos
      · simp only [w, if_neg hj] at hpos
        simp only [t, if_neg hj, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨r, hr⟩ := hI.par γ
        have hb := hI.bal γ
        dsimp only [a, p] at hpos ⊢
        omega

  obtain ⟨f, hfi, hft⟩ := hall_of_weights t w (e * k) (Nat.mul_pos he hk) hrow hcol hsupp
  have hcard : Fintype.card ({v // v ∈ S} ⊕ Fin k) = Fintype.card (Fin n) := by
    simp [Fintype.card_sum, hn]
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, hcard⟩, fun v => hft (Sum.inl v),
    ?_, fun j hj => ?_⟩
  · have := hft (Sum.inr ⟨0, hk⟩)
    simp only [t, if_pos rfl, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · have := hft (Sum.inr j)
    simp only [t, if_neg hj, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this

end TwoClique
-- ===== Place2 =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

lemma acnt_upd (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n)) {S : Finset V}
    {c : V → V → Fin n} {u : V} (g : V → Fin n) (hu : u ∉ S) (hadjv : ∀ v ∈ S, F.Adj v u)
    (hadju : ∀ w ∈ S, F.Adj u w) (γ : Fin n) :
    acnt F P (insert u S) (upd c u g) γ =
      (if γ ∈ (univ \ P u) \ S.image g then 1 else 0) +
        (S.filter (fun v => γ ∈ (need F P S c v).erase (g v))).card := by
  unfold acnt
  rw [Finset.filter_insert, need_upd_self F P g hadju]
  have : (S.filter (fun v => γ ∈ need F P (insert u S) (upd c u g) v)) =
      S.filter (fun v => γ ∈ (need F P S c v).erase (g v)) :=
    Finset.filter_congr fun v hv => by rw [need_upd_of_mem F P g hu hv (hadjv v hv)]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hu (Finset.mem_filter.1 h').1), this]; ring
  · rw [this]; ring

lemma pcnt_insert (P : V → Finset (Fin n)) {S : Finset V} {u : V} (hu : u ∉ S) (γ : Fin n) :
    pcnt P (insert u S) γ + (if P u = {γ} then 1 else 0) = pcnt P S γ := by
  unfold pcnt
  have hc : (insert u S)ᶜ = Sᶜ.erase u := by ext x; simp
  rw [hc, Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hu, h⟩)]
    have : 0 < (Sᶜ.filter (fun x => P x = {γ})).card :=
      Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_compl.2 hu, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (s := Sᶜ.filter (fun x => P x = {γ})) (fun h' => h (Finset.mem_filter.1 h').2)]; simp

lemma card_filter_erase_hit (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} (g : V → Fin n)
    (hinj : ∀ v ∈ S, ∀ w ∈ S, g v = g w → v = w) {v0 : V} (hv0 : v0 ∈ S)
    (hneed : g v0 ∈ need F P S c v0) :
    (S.filter (fun v => g v0 ∈ (need F P S c v).erase (g v))).card + 1 = acnt F P S c (g v0) := by
  unfold acnt
  have : S.filter (fun v => g v0 ∈ (need F P S c v).erase (g v)) =
      (S.filter (fun v => g v0 ∈ need F P S c v)).erase v0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hne, hm⟩
      exact ⟨fun h => hne (h ▸ rfl), hv, hm⟩
    · rintro ⟨hne, hv, hm⟩
      exact ⟨hv, fun h => hne (hinj v hv v0 hv0 h.symm), hm⟩
  rw [this, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv0, hneed⟩)]

lemma card_filter_erase_miss (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} (g : V → Fin n) {γ : Fin n} (hγ : γ ∉ S.image g) :
    (S.filter (fun v => γ ∈ (need F P S c v).erase (g v))).card = acnt F P S c γ := by
  unfold acnt
  congr 1
  refine Finset.filter_congr fun v hv => ?_
  rw [Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => hγ (Finset.mem_image.2 ⟨v, hv, h'.symm⟩), h⟩⟩

end TwoClique
-- ===== Place3 =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- One detachment step (CONJD.md Lemma 1.1, inductive step): place one unplaced vertex. -/
theorem place_one (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    (S : Finset V) (c : V → V → Fin n) (hV : Fintype.card V = n) (hI : Inv F P S c)
    (hk : 0 < Sᶜ.card) :
    ∃ u ∉ S, ∃ c' : V → V → Fin n, (∀ v ∈ S, ∀ w ∈ S, c' v w = c v w) ∧
      Inv F P (insert u S) c' := by
  classical
  obtain ⟨f, hfb, hfin, hhole, hgrp⟩ := exists_slot_matching F P S c hV hI hk
  set γ0 := f (Sum.inr ⟨0, hk⟩) with hγ0
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hhole
  rw [Finset.mem_filter, Finset.mem_compl] at hu
  obtain ⟨huS, hPu⟩ := hu
  let g : V → Fin n := fun y => if h : y ∈ S then f (Sum.inl ⟨y, h⟩) else γ0
  have hg : ∀ v (hv : v ∈ S), g v = f (Sum.inl ⟨v, hv⟩) := fun v hv => by simp [g, hv]
  have hg_need : ∀ v ∈ S, g v ∈ need F P S c v := fun v hv => by rw [hg v hv]; exact hfin ⟨v, hv⟩
  have hg_inj : ∀ v ∈ S, ∀ w ∈ S, g v = g w → v = w := by
    intro v hv w hw h
    rw [hg v hv, hg w hw] at h
    have := hfb.1 h
    simpa using this
  have hg_ne0 : ∀ v ∈ S, g v ≠ γ0 := by
    intro v hv h
    rw [hg v hv] at h
    exact absurd (hfb.1 h) (by simp)
  have hne : ∀ w ∈ S, w ≠ u := fun w hw h => huS (h ▸ hw)
  have hadju : ∀ w ∈ S, F.Adj u w := fun w hw => hI.uadj u huS w (hne w hw)
  have hadjv : ∀ v ∈ S, F.Adj v u := fun v hv => (hadju v hv).symm
  -- need sets after placing u
  have hneedv : ∀ v ∈ S, need F P (insert u S) (upd c u g) v = (need F P S c v).erase (g v) :=
    fun v hv => need_upd_of_mem F P g huS hv (hadjv v hv)
  have hneedu : need F P (insert u S) (upd c u g) u = (univ \ P u) \ S.image g :=
    need_upd_self F P g hadju
  have hkc : (insert u S)ᶜ.card + 1 = Sᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem huS]
    have := Finset.card_le_univ S
    have : S.card + 1 ≤ Fintype.card V := by
      rw [← Finset.card_insert_of_notMem huS]; exact Finset.card_le_univ _
    omega
  have himg : (S.image g).card = S.card := Finset.card_image_of_injOn fun v hv w hw h =>
    hg_inj v hv w hw h
  have hnS : n = S.card + Sᶜ.card := by
    rw [Finset.card_compl, hV]; have := hV ▸ Finset.card_le_univ S; omega
  have hcount : ∀ γ, (acnt F P (insert u S) (upd c u g) γ + pcnt P (insert u S) γ + 1 =
      acnt F P S c γ + pcnt P S γ) ∨
      (acnt F P (insert u S) (upd c u g) γ + pcnt P (insert u S) γ =
        acnt F P S c γ + pcnt P S γ + 1 ∧ acnt F P S c γ + pcnt P S γ + 2 ≤ Sᶜ.card) := by
    intro γ
    have hA := acnt_upd F P (c := c) g huS hadjv hadju γ
    have hP := pcnt_insert P huS γ
    obtain ⟨q, rfl⟩ := hfb.2 γ
    rcases q with ⟨v0, hv0⟩ | j
    · left
      rw [← hg v0 hv0] at hA hP ⊢
      have hin : g v0 ∈ S.image g := Finset.mem_image.2 ⟨v0, hv0, rfl⟩
      rw [if_neg (fun h => (Finset.mem_sdiff.1 h).2 hin)] at hA
      rw [hPu, if_neg (fun h => hg_ne0 v0 hv0 (Finset.singleton_inj.1 h).symm)] at hP
      have := card_filter_erase_hit F P (c := c) g hg_inj hv0 (hg_need v0 hv0)
      omega
    · have hnotimg : f (Sum.inr j) ∉ S.image g := by
        intro h
        obtain ⟨w, hw, hw'⟩ := Finset.mem_image.1 h
        rw [hg w hw] at hw'
        exact absurd (hfb.1 hw') (by simp)
      have hF := card_filter_erase_miss F P (c := c) g hnotimg
      by_cases hj : j = ⟨0, hk⟩
      · left
        subst hj
        rw [if_neg (fun h => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).2 (by rw [hPu]; simp [γ0]))]
          at hA
        rw [hPu, if_pos rfl] at hP
        omega
      · right
        have hne0 : f (Sum.inr j) ≠ γ0 := fun h => hj (by simpa using hfb.1 h)
        rw [if_pos (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
          by rw [hPu]; simpa using hne0⟩, hnotimg⟩)] at hA
        rw [hPu, if_neg (fun h => hne0 (Finset.singleton_inj.1 h).symm)] at hP
        exact ⟨by omega, hgrp j hj⟩
  refine ⟨u, huS, upd c u g, fun v hv w hw => upd_of_ne (hne v hv) (hne w hw), ?_⟩
  refine ⟨upd_symm hI.symm u g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- proper
    intro v hv w hw w' hw' hvw hvw' heq
    rw [Finset.mem_insert] at hv hw hw'
    rcases hv with rfl | hv
    · have hw2 : w ∈ S := hw.resolve_left (fun h => F.irrefl (h ▸ hvw))
      have hw2' : w' ∈ S := hw'.resolve_left (fun h => F.irrefl (h ▸ hvw'))
      rw [upd_left, upd_left] at heq
      exact hg_inj w hw2 w' hw2' heq
    · have hvu := hne v hv
      have key : ∀ x ∈ S, F.Adj v x → upd c u g v x ≠ g v := by
        intro x hx hvx h
        rw [upd_of_ne hvu (hne x hx)] at h
        have := hg_need v hv
        unfold need seen at this
        exact (Finset.mem_sdiff.1 this).2 (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hvx⟩, h⟩)
      rcases hw with rfl | hw <;> rcases hw' with rfl | hw'
      · rfl
      · rw [upd_right c g hvu] at heq; exact absurd heq.symm (key w' hw' hvw')
      · rw [upd_right c g hvu] at heq; exact absurd heq (key w hw hvw)
      · rw [upd_of_ne hvu (hne w hw), upd_of_ne hvu (hne w' hw')] at heq
        exact hI.proper v hv w hw w' hw' hvw hvw' heq
  · -- avoid
    intro v hv w hw hvw
    rw [Finset.mem_insert] at hv hw
    rcases hv with rfl | hv
    · have hw2 : w ∈ S := hw.resolve_left (fun h => F.irrefl (h ▸ hvw))
      rw [upd_left, hPu, Finset.mem_singleton]
      exact hg_ne0 w hw2
    · rcases hw with rfl | hw
      · rw [upd_right c g (hne v hv)]
        have := hg_need v hv
        unfold need at this
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 this).1).2
      · rw [upd_of_ne (hne v hv) (hne w hw)]; exact hI.avoid v hv w hw hvw
  · intro x hx; exact hI.uadj x (fun h => hx (Finset.mem_insert_of_mem h))
  · intro x hx; exact hI.hole x (fun h => hx (Finset.mem_insert_of_mem h))
  · -- needcard
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · have hsub : S.image g ⊆ univ \ ({γ0} : Finset (Fin n)) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
        simp [hg_ne0 w hw]
      rw [hneedu, hPu, Finset.card_sdiff_of_subset hsub,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin, himg]
      omega
    · rw [hneedv v hv, Finset.card_erase_of_mem (hg_need v hv), hI.needcard v hv]; omega
  · -- bal
    intro γ
    rcases hcount γ with h | ⟨h, h2⟩
    · have := hI.bal γ; omega
    · omega
  · -- par
    intro γ
    obtain ⟨r, hr⟩ := hI.par γ
    have hb := hI.bal γ
    rcases hcount γ with h | ⟨h, h2⟩
    · exact ⟨r, by omega⟩
    · exact ⟨r - 1, by omega⟩

end TwoClique
-- ===== Complete =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Theorem C (sufficiency) of CONJD.md: a valid state extends to a full colouring in which every
vertex `v` sees exactly the colours outside `P v`. -/
theorem complete (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    (hV : Fintype.card V = n) :
    ∀ k (S : Finset V) (c : V → V → Fin n), Sᶜ.card = k → Inv F P S c →
      ∃ c' : V → V → Fin n, (∀ v ∈ S, ∀ w ∈ S, c' v w = c v w) ∧ (∀ x y, c' x y = c' y x) ∧
        (∀ v a b, F.Adj v a → F.Adj v b → c' v a = c' v b → a = b) ∧
        ∀ v γ, ((∃ w, F.Adj v w ∧ c' v w = γ) ↔ γ ∉ P v) := by
  intro k
  induction k with
  | zero =>
    intro S c hk hI
    have hS : S = univ := by
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hk; exact hk
    subst hS
    refine ⟨c, fun _ _ _ _ => rfl, hI.symm, fun v a b ha hb h =>
      hI.proper v (mem_univ _) a (mem_univ _) b (mem_univ _) ha hb h, fun v γ => ?_⟩
    have h0 : need F P univ c v = ∅ := by
      rw [← Finset.card_eq_zero, hI.needcard v (mem_univ _)]; simp
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hI.avoid v (mem_univ _) w (mem_univ _) hw
    · intro hγ
      by_contra hno
      have : γ ∈ need F P univ c v := by
        unfold need seen
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        exact ⟨hγ, fun ⟨w, hw, h⟩ => hno ⟨w, hw, h⟩⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
  | succ k ih =>
    intro S c hk hI
    obtain ⟨u, hu, c1, hagree, hI1⟩ := place_one F P S c hV hI (by omega)
    have hk1 : (insert u S)ᶜ.card = k := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hu]
      rw [Finset.card_compl] at hk; omega
    obtain ⟨c', h1, h2, h3, h4⟩ := ih (insert u S) c1 hk1 hI1
    exact ⟨c', fun v hv w hw => (h1 v (mem_insert_of_mem hv) w (mem_insert_of_mem hw)).trans
      (hagree v hv w hw), h2, h3, h4⟩

end TwoClique
-- ===== Greedy =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- greedy list edge-colouring: if at every edge `vw` the forbidden budget
`|P v| + |P w| + (deg v - 1) + (deg w - 1)` is below `n`, the graph has a proper `n`-edge-colouring
in which no edge at `v` gets a colour of `P v`. -/
theorem greedy (K : SimpleGraph V) [DecidableRel K.Adj] (P : V → Finset (Fin n)) (hn : 0 < n)
    (hb : ∀ v w, K.Adj v w → (P v).card + (P w).card + K.degree v + K.degree w < n + 2) :
    ∃ c : V → V → Fin n, (∀ x y, c x y = c y x) ∧
      (∀ v a b, K.Adj v a → K.Adj v b → c v a = c v b → a = b) ∧
      (∀ v w, K.Adj v w → c v w ∉ P v) := by
  classical
  suffices h : ∀ D : Finset (Sym2 V), D ⊆ K.edgeFinset →
      ∃ c : V → V → Fin n, (∀ x y, c x y = c y x) ∧
        (∀ v a b, s(v, a) ∈ D → s(v, b) ∈ D → c v a = c v b → a = b) ∧
        (∀ v w, s(v, w) ∈ D → c v w ∉ P v) by
    obtain ⟨c, h1, h2, h3⟩ := h K.edgeFinset subset_rfl
    exact ⟨c, h1, fun v a b ha hb hab => h2 v a b (by simpa using ha) (by simpa using hb) hab,
      fun v w h => h3 v w (by simpa using h)⟩
  intro D
  induction D using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ _ => ⟨0, hn⟩, fun _ _ => rfl, by simp, by simp⟩
  | @insert e D he ih =>
    intro hsub
    obtain ⟨c, hs, hp, ha⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    have heK : e ∈ K.edgeFinset := hsub (Finset.mem_insert_self _ _)
    induction e using Sym2.ind with
    | _ v w =>
    have hvw : K.Adj v w := by simpa using heK
    -- colours already used at x by D-edges
    let used : V → Finset (Fin n) := fun x =>
      (univ.filter (fun y => s(x, y) ∈ D)).image (c x)
    have hused : ∀ x y, K.Adj x y → s(x, y) ∉ D →
        (used x).card + 1 ≤ K.degree x := by
      intro x y hxy hxyD
      refine (Nat.add_le_add_right Finset.card_image_le 1).trans ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub2 : insert y (univ.filter (fun z => s(x, z) ∈ D)) ⊆ K.neighborFinset x := by
        intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simpa using hxy
        · have := hsub (Finset.mem_insert_of_mem (Finset.mem_filter.1 hz).2)
          simpa using this
      have hy : y ∉ univ.filter (fun z => s(x, z) ∈ D) := by simpa using hxyD
      have := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hy] at this
      exact this
    have hu1 := hused v w hvw he
    have hu2 := hused w v hvw.symm (by rwa [Sym2.eq_swap])
    have hb1 := hb v w hvw
    let forb := P v ∪ P w ∪ used v ∪ used w
    have hfc : forb.card < n := by
      show (P v ∪ P w ∪ used v ∪ used w).card < n
      have := Finset.card_union_le (P v ∪ P w ∪ used v) (used w)
      have := Finset.card_union_le (P v ∪ P w) (used v)
      have := Finset.card_union_le (P v) (P w)
      omega
    obtain ⟨γ, -, hγ⟩ : ∃ γ ∈ (univ : Finset (Fin n)), γ ∉ forb := by
      by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ forb := fun x _ => h x (mem_univ _)
      have := Finset.card_le_card this
      simp at this; omega
    simp only [forb, Finset.mem_union, not_or] at hγ
    obtain ⟨⟨⟨hγv, hγw⟩, hγuv⟩, hγuw⟩ := hγ
    refine ⟨fun x y => if s(x, y) = s(v, w) then γ else c x y, ?_, ?_, ?_⟩
    · intro x y; simp only [Sym2.eq_swap (a := x), hs x y]
    · intro x a b hxa hxb hab
      rw [Finset.mem_insert] at hxa hxb
      by_cases ea : s(x, a) = s(v, w) <;> by_cases eb : s(x, b) = s(v, w)
      · rw [← eb] at ea
        rcases Sym2.eq_iff.1 ea with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact h
        · rw [h1] at h2; exact h2
      · simp only [if_pos ea, if_neg eb] at hab
        have hbD := hxb.resolve_left eb
        have hx : x = v ∨ x = w := by
          rcases Sym2.eq_iff.1 ea with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
        rcases hx with rfl | rfl
        · exact absurd (Finset.mem_image.2 ⟨b, by simpa using hbD, hab.symm⟩) hγuv
        · exact absurd (Finset.mem_image.2 ⟨b, by simpa using hbD, hab.symm⟩) hγuw
      · simp only [if_neg ea, if_pos eb] at hab
        have haD := hxa.resolve_left ea
        have hx : x = v ∨ x = w := by
          rcases Sym2.eq_iff.1 eb with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
        rcases hx with rfl | rfl
        · exact absurd (Finset.mem_image.2 ⟨a, by simpa using haD, hab⟩) hγuv
        · exact absurd (Finset.mem_image.2 ⟨a, by simpa using haD, hab⟩) hγuw
      · simp only [if_neg ea, if_neg eb] at hab
        exact hp x a b (hxa.resolve_left ea) (hxb.resolve_left eb) hab
    · intro x y hxy
      rw [Finset.mem_insert] at hxy
      by_cases e1 : s(x, y) = s(v, w)
      · simp only [if_pos e1]
        rcases Sym2.eq_iff.1 e1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hγv
        · exact hγw
      · simp only [if_neg e1]; exact ha x y (hxy.resolve_left e1)

end TwoClique
-- ===== Init =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- touched vertices: those with a non-neighbour -/
def touched (F : SimpleGraph V) [DecidableRel F.Adj] : Finset V :=
  univ.filter (fun v => ∃ w, w ≠ v ∧ ¬ F.Adj v w)

lemma adj_of_not_touched {F : SimpleGraph V} [DecidableRel F.Adj] {u : V} (hu : u ∉ touched F) :
    ∀ x, x ≠ u → F.Adj u x := by
  intro x hx
  by_contra h
  exact hu (Finset.mem_filter.2 ⟨mem_univ _, x, hx, h⟩)

/-- degree of a touched vertex = touched neighbours + all untouched vertices -/
lemma degree_split (F : SimpleGraph V) [DecidableRel F.Adj] {v : V} (hv : v ∈ touched F) :
    F.degree v = ((touched F).filter (fun w => F.Adj v w)).card + (touched F)ᶜ.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : F.neighborFinset v = ((touched F).filter (fun w => F.Adj v w)) ∪ (touched F)ᶜ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl]
    constructor
    · intro h; by_cases hw : w ∈ touched F
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr hw
    · rintro (⟨-, h⟩ | hw)
      · exact h
      · exact (adj_of_not_touched hw v (fun h => hw (h ▸ hv))).symm
  rw [this, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro w hw hw'
  exact (Finset.mem_compl.1 hw') (Finset.mem_filter.1 hw).1

lemma degree_untouched (F : SimpleGraph V) [DecidableRel F.Adj] {u : V} (hu : u ∉ touched F) :
    F.degree u + 1 = Fintype.card V := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : F.neighborFinset u = univ.erase u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => (F.ne_of_adj h).symm, fun h => adj_of_not_touched hu w h⟩
  rw [this, Finset.card_erase_add_one (mem_univ _), Finset.card_univ]

/-- Theorem D (general form) of CONJD.md. -/
theorem side (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    (hV : Fintype.card V = n) (hodd : Odd n)
    (hA1 : ∀ v, (P v).card + F.degree v = n)
    (hA2 : ∀ γ, Odd (univ.filter (fun v => γ ∈ P v)).card)
    (hD1 : 2 * (touched F).card ≤ n + 1)
    (hD2 : ∀ γ, ((touched F).filter (fun v => γ ∉ P v)).card ≤
      ((touched F)ᶜ.filter (fun v => γ ∉ P v)).card) :
    ∃ c : V → V → Fin n, (∀ x y, c x y = c y x) ∧
      (∀ v a b, F.Adj v a → F.Adj v b → c v a = c v b → a = b) ∧
      ∀ v γ, ((∃ w, F.Adj v w ∧ c v w = γ) ↔ γ ∉ P v) := by
  classical
  set T := touched F with hT
  have hn : 0 < n := hodd.pos
  let K : SimpleGraph V :=
    { Adj := fun v w => v ∈ T ∧ w ∈ T ∧ F.Adj v w
      symm := ⟨fun v w h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun v h => F.irrefl h.2.2⟩ }
  have hKdeg : ∀ v ∈ T, K.degree v = (T.filter (fun w => F.Adj v w)).card := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [K, hv]
  have hTc : T.card + Tᶜ.card = n := by rw [Finset.card_add_card_compl, hV]
  have hPK : ∀ v ∈ T, (P v).card + K.degree v = T.card := by
    intro v hv
    have := hA1 v
    rw [degree_split F hv, ← hKdeg v hv, ← hT] at this
    omega
  obtain ⟨c, hcs, hcp, hca⟩ := greedy K P hn (fun v w h => by
    have := hPK v h.1; have := hPK w h.2.1; omega)
  have hI : Inv F P T c := by
    refine ⟨hcs, fun v hv w hw w' hw' h1 h2 h => hcp v w w' ⟨hv, hw, h1⟩ ⟨hv, hw', h2⟩ h,
      fun v hv w hw h => hca v w ⟨hv, hw, h⟩, fun u hu => adj_of_not_touched hu,
      fun u hu => ?_, fun v hv => ?_, fun γ => ?_, fun γ => ?_⟩
    · have := hA1 u; have := degree_untouched F hu; omega
    · -- needcard
      have hseen : (seen F T c v).card = K.degree v := by
        rw [hKdeg v hv]
        unfold seen
        exact Finset.card_image_of_injOn fun a ha b hb h =>
          hcp v a b ⟨hv, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
            ⟨hv, (Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩ h
      have hsub : seen F T c v ⊆ univ \ P v := by
        intro γ hγ
        unfold seen at hγ
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hγ
        rw [Finset.mem_filter] at hw
        simpa using hca v w ⟨hv, hw.1, hw.2⟩
      unfold need
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (subset_univ _),
        Finset.card_univ, Fintype.card_fin, hseen]
      have := hPK v hv
      omega
    · -- bal
      have h1 : acnt F P T c γ ≤ (T.filter (fun v => γ ∉ P v)).card := by
        unfold acnt
        refine Finset.card_le_card fun v hv => ?_
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, fun h => ?_⟩
        have := hv.2; unfold need at this
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 this).1).2 h
      have h2 := Finset.card_filter_add_card_filter_not (s := Tᶜ) (fun v => γ ∈ P v)
      have h3 : pcnt P T γ = (Tᶜ.filter (fun v => γ ∈ P v)).card := by
        unfold pcnt
        congr 1
        refine Finset.filter_congr fun u hu => ?_
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by
          have := hA1 u; have := degree_untouched F (Finset.mem_compl.1 hu); omega :
          (P u).card = 1)
        rw [ha]; simp [eq_comm]
      have := hD2 γ
      omega
    · -- par
      -- W = touched vertices that already see γ on a core edge: an even number (a matching)
      let M : SimpleGraph V :=
        { Adj := fun v w => v ∈ T ∧ w ∈ T ∧ F.Adj v w ∧ c v w = γ
          symm := ⟨fun v w h => ⟨h.2.1, h.1, h.2.2.1.symm, (hcs w v).trans h.2.2.2⟩⟩
          loopless := ⟨fun v h => F.irrefl h.2.2.1⟩ }
      let W := T.filter (fun v => γ ∈ seen F T c v)
      have hMdeg : ∀ v, M.degree v ≤ 1 := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
        intro a ha b hb
        rw [SimpleGraph.mem_neighborFinset] at ha hb
        exact hcp v a b ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩ (ha.2.2.2.trans hb.2.2.2.symm)
      have hW : W = univ.filter (fun v => Odd (M.degree v)) := by
        ext v
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (v ∈ T ∧ γ ∈ seen F T c v) ↔ 0 < M.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
          unfold seen
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨hv, w, ⟨hw, hvw⟩, hc⟩
            exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨hv, hw, hvw, hc⟩⟩
          · rintro ⟨w, hw⟩
            rw [SimpleGraph.mem_neighborFinset] at hw
            exact ⟨hw.1, w, ⟨hw.2.1, hw.2.2.1⟩, hw.2.2.2⟩
        rw [h1]
        have := hMdeg v
        constructor
        · intro h; have : M.degree v = 1 := by omega
          rw [this]; exact odd_one
        · intro h; exact h.pos
      have hWeven : Even W.card := by rw [hW]; exact M.even_card_odd_degree_vertices
      have hsplit : acnt F P T c γ + W.card = (T.filter (fun v => γ ∉ P v)).card := by
        unfold acnt
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext v
          simp only [W, need, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hv, h1, -⟩ | ⟨hv, h2⟩)
            · exact ⟨hv, h1⟩
            · refine ⟨hv, fun hP => ?_⟩
              unfold seen at h2
              obtain ⟨w, hw, hc⟩ := Finset.mem_image.1 h2
              rw [Finset.mem_filter] at hw
              exact hca v w ⟨hv, hw.1, hw.2⟩ (hc ▸ hP)
          · rintro ⟨hv, h1⟩
            by_cases h2 : γ ∈ seen F T c v
            · exact Or.inr ⟨hv, h2⟩
            · exact Or.inl ⟨hv, h1, h2⟩
        · rw [Finset.disjoint_left]
          intro v h1 h2
          simp only [W, need, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
          exact h1.2.2 h2.2
      have hall : (T.filter (fun v => γ ∉ P v)).card + (Tᶜ.filter (fun v => γ ∉ P v)).card +
          (univ.filter (fun v => γ ∈ P v)).card = n := by
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl,
          add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, hV]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_compl.1 (Finset.mem_filter.1 h2).1) (Finset.mem_filter.1 h1).1
      have h2 := Finset.card_filter_add_card_filter_not (s := Tᶜ) (fun v => γ ∈ P v)
      have h3 : pcnt P T γ = (Tᶜ.filter (fun v => γ ∈ P v)).card := by
        unfold pcnt
        congr 1
        refine Finset.filter_congr fun u hu => ?_
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by
          have := hA1 u; have := degree_untouched F (Finset.mem_compl.1 hu); omega :
          (P u).card = 1)
        rw [ha]; simp [eq_comm]
      have h4 := hD2 γ
      obtain ⟨w, hw⟩ := hWeven
      obtain ⟨x, hx⟩ := hA2 γ
      obtain ⟨m, hm⟩ := hodd
      refine ⟨m - x - (T.filter (fun v => γ ∉ P v)).card + w, ?_⟩
      omega
  obtain ⟨c', -, h2, h3, h4⟩ := complete F P hV _ T c rfl hI
  exact ⟨c', h2, h3, h4⟩

end TwoClique
-- ===== Count =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- number of non-neighbours of `x` inside the side `S` -/
def nd (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) : ℕ :=
  ((S.erase x).filter (fun y => ¬ G.Adj x y)).card

/-- twice the number of non-edges inside `S` -/
def NS (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) : ℕ := ∑ x ∈ S, nd G S x

lemma side_deg (G : SimpleGraph W) [DecidableRel G.Adj] {S : Finset W} {x : W} (hx : x ∈ S) :
    (S.filter (G.Adj x)).card + nd G S x + 1 = S.card := by
  unfold nd
  have h1 : S.filter (G.Adj x) = (S.erase x).filter (G.Adj x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hx]

lemma deg_split (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) :
    (S.filter (G.Adj x)).card + (Sᶜ.filter (G.Adj x)).card = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      SimpleGraph.mem_neighborFinset]; tauto
  · rw [Finset.disjoint_left]; intro y h1 h2
    exact (Finset.mem_compl.1 (Finset.mem_filter.1 h2).1) (Finset.mem_filter.1 h1).1

lemma cross_deg (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ} (hreg : G.IsRegularOfDegree n)
    {S : Finset W} (hS : S.card = n) {x : W} (hx : x ∈ S) :
    (Sᶜ.filter (G.Adj x)).card = nd G S x + 1 := by
  have h1 := side_deg G hx
  have h2 := deg_split G S x
  rw [hreg x] at h2
  omega

lemma sum_cross_deg (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ}
    (hreg : G.IsRegularOfDegree n) {S : Finset W} (hS : S.card = n) :
    ∑ x ∈ S, (Sᶜ.filter (G.Adj x)).card = n + NS G S := by
  unfold NS
  rw [Finset.sum_congr rfl fun x hx => cross_deg G hreg hS hx, Finset.sum_add_distrib]
  simp [hS, add_comm]

lemma NS_even (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) : Even (NS G S) := by
  classical
  let H : SimpleGraph W :=
    { Adj := fun x y => x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y
      symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2 h'.symm⟩⟩
      loopless := ⟨fun x h => h.2.2.1 rfl⟩ }
  have hdeg : ∀ x, H.degree x = if x ∈ S then nd G S x else 0 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hx
    · unfold nd; congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, H]
      tauto
    · rw [Finset.card_eq_zero]; ext y
      simp only [SimpleGraph.mem_neighborFinset, H, Finset.notMem_empty, iff_false]
      tauto
  have := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at this
  rw [Finset.sum_ite_mem, Finset.univ_inter] at this
  unfold NS; rw [this]; exact even_two_mul _

lemma nd_le_half (G : SimpleGraph W) [DecidableRel G.Adj] {S : Finset W} {x : W} (hx : x ∈ S) :
    2 * nd G S x ≤ NS G S := by
  unfold NS
  set R := (S.erase x).filter (fun y => ¬ G.Adj x y)
  have hR : R ⊆ S := fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1
  have hxR : x ∉ R := fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  have hpos : ∀ y ∈ R, 1 ≤ nd G S y := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_erase] at hy
    unfold nd
    refine Finset.card_pos.2 ⟨x, ?_⟩
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨fun h => hy.1.1 h.symm, hx⟩, fun h => hy.2 h.symm⟩
  calc 2 * nd G S x = nd G S x + R.card := by unfold nd; ring
    _ ≤ nd G S x + ∑ y ∈ R, nd G S y := by
        have := Finset.card_nsmul_le_sum R (nd G S) 1 hpos
        simp only [smul_eq_mul, mul_one] at this
        exact Nat.add_le_add_left this _
    _ = ∑ y ∈ insert x R, nd G S y := by rw [Finset.sum_insert hxR]
    _ ≤ ∑ y ∈ S, nd G S y := Finset.sum_le_sum_of_subset (Finset.insert_subset hx hR)

lemma touched_le (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) :
    (S.filter (fun x => 0 < nd G S x)).card ≤ NS G S := by
  unfold NS
  calc (S.filter (fun x => 0 < nd G S x)).card ≤ ∑ x ∈ S.filter (fun x => 0 < nd G S x), nd G S x := by
        have := Finset.card_nsmul_le_sum (S.filter (fun x => 0 < nd G S x)) (nd G S) 1
          (fun x hx => (Finset.mem_filter.1 hx).2)
        simpa using this
    _ ≤ ∑ x ∈ S, nd G S x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end TwoClique
-- ===== SideApply =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma card_filter_subtype (S : Finset W) (p : W → Prop) [DecidablePred p] :
    (univ.filter (fun y : {x // x ∈ S} => p y.1)).card = (S.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

/-- Apply the side theorem to one side `S` of a balanced split, with the cross edges coloured by `χ`. -/
theorem side_apply (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ} (hodd : Odd n)
    (hreg : G.IsRegularOfDegree n) (S : Finset W) (hS : S.card = n) (χ : W → W → Fin n)
    (hprop : ∀ x ∈ S, ∀ y ∉ S, ∀ y' ∉ S, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y')
    (hcls : ∀ γ, (S.filter (fun x => ∃ y ∉ S, G.Adj x y ∧ χ x y = γ)).card = 1 ∨
      (S.filter (fun x => ∃ y ∉ S, G.Adj x y ∧ χ x y = γ)).card = 3)
    (hN : 2 * NS G S + 3 ≤ n) :
    ∃ cS : W → W → Fin n, (∀ x y, cS x y = cS y x) ∧
      (∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → cS x a = cS x b → a = b) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∉ S, G.Adj x z → cS x y ≠ χ x z) := by
  classical
  have hn : 0 < n := hodd.pos
  let V := {x // x ∈ S}
  have hV : Fintype.card V = n := by simp [V, hS]
  let F : SimpleGraph V :=
    { Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun x y h => h.symm⟩
      loopless := ⟨fun x h => G.irrefl h⟩ }
  letI : DecidableRel F.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  let P : V → Finset (Fin n) := fun x => (Sᶜ.filter (G.Adj x.1)).image (χ x.1)
  have hFdeg : ∀ x : V, F.degree x = (S.filter (G.Adj x.1)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_subtype S (G.Adj x.1)]
    congr 1; ext y; simp [F]; exact fun _ => Finset.mem_attach _ _
  have hPcard : ∀ x : V, (P x).card = (Sᶜ.filter (G.Adj x.1)).card := by
    intro x
    refine Finset.card_image_of_injOn fun y hy y' hy' h => ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_compl] at hy hy'
    exact hprop x.1 x.2 y hy.1 y' hy'.1 hy.2 hy'.2 h
  have hA1 : ∀ x : V, (P x).card + F.degree x = n := by
    intro x
    rw [hPcard, hFdeg, add_comm, deg_split, hreg]
  have hX : ∀ γ, (univ.filter (fun x : V => γ ∈ P x)).card =
      (S.filter (fun x => ∃ y ∉ S, G.Adj x y ∧ χ x y = γ)).card := by
    intro γ
    rw [← card_filter_subtype S]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_image,
      Finset.mem_compl]
    exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩
  have hA2 : ∀ γ, Odd (univ.filter (fun x : V => γ ∈ P x)).card := by
    intro γ; rw [hX]
    rcases hcls γ with h | h <;> rw [h] <;> decide
  have htouch : (touched F).card ≤ NS G S := by
    refine le_trans (le_of_eq ?_) (touched_le G S)
    unfold touched
    rw [← card_filter_subtype S]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold nd
    rw [Finset.card_pos]
    constructor
    · rintro ⟨w, hw, hnadj⟩
      exact ⟨w.1, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h => hw (Subtype.ext h), w.2⟩, hnadj⟩⟩
    · rintro ⟨w, hw⟩
      rw [Finset.mem_filter, Finset.mem_erase] at hw
      exact ⟨⟨w, hw.1.2⟩, fun h => hw.1.1 (congrArg Subtype.val h), hw.2⟩
  have hD1 : 2 * (touched F).card ≤ n + 1 := by omega
  have hD2 : ∀ γ, ((touched F).filter (fun v => γ ∉ P v)).card ≤
      ((touched F)ᶜ.filter (fun v => γ ∉ P v)).card := by
    intro γ
    have h1 := Finset.card_filter_le (touched F) (fun v => γ ∉ P v)
    have h2 := Finset.card_filter_add_card_filter_not (s := (touched F)ᶜ) (fun v => γ ∈ P v)
    have h3 : ((touched F)ᶜ.filter (fun v => γ ∈ P v)).card ≤ 3 := by
      have := Finset.card_le_card (Finset.filter_subset_filter (fun v => γ ∈ P v)
        (Finset.subset_univ (touched F)ᶜ))
      rw [hX] at this
      rcases hcls γ with h | h <;> omega
    have h4 : (touched F)ᶜ.card + (touched F).card = n := by
      rw [add_comm, Finset.card_add_card_compl, hV]
    omega
  obtain ⟨c, hcs, hcp, hcc⟩ := side F P hV hodd hA1 hA2 hD1 hD2
  let z : Fin n := ⟨0, hn⟩
  refine ⟨fun x y => if hx : x ∈ S then if hy : y ∈ S then c ⟨x, hx⟩ ⟨y, hy⟩ else z else z,
    ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hcs]
  · intro x hx a ha b hb hxa hxb h
    simp only [hx, ha, hb, dite_true] at h
    have := hcp ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ hxa hxb h
    exact congrArg Subtype.val this
  · intro x hx y hy hxy w hw hxw h
    simp only [hx, hy, dite_true] at h
    have hsee : ∃ y' : V, F.Adj ⟨x, hx⟩ y' ∧ c ⟨x, hx⟩ y' = χ x w := ⟨⟨y, hy⟩, hxy, h⟩
    rw [hcc] at hsee
    exact hsee (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_compl.2 hw, hxw⟩, rfl⟩)

end TwoClique
-- ===== Split =====

open Finset

namespace TwoClique

/-- Split a finite set, already partitioned by `κ` into classes, into parts of size 1 and 3, each part
inside one `κ`-class, using exactly `h` triples (possible when the classes contain `h` disjoint
triples in total).  The `m = |E| - 2h` parts are labelled `0, …, m-1` by `β`. -/
theorem split_triples {α : Type*} [DecidableEq α] {q : ℕ} (κ : α → Fin q) :
    ∀ h (E : Finset α) (m : ℕ), m + 2 * h = E.card →
      h ≤ ∑ i, (E.filter (fun x => κ x = i)).card / 3 →
      ∃ β : α → ℕ, (∀ x ∈ E, β x < m) ∧ (∀ x ∈ E, ∀ y ∈ E, β x = β y → κ x = κ y) ∧
        ∀ j < m, (E.filter (fun x => β x = j)).card = 1 ∨ (E.filter (fun x => β x = j)).card = 3 := by
  intro h
  induction h with
  | zero =>
    intro E m hm _
    simp only [mul_zero, add_zero] at hm
    subst hm
    refine ⟨fun x => if hx : x ∈ E then (E.equivFin ⟨x, hx⟩).val else 0, ?_, ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy hxy
      simp only [hx, hy, dite_true] at hxy
      have := E.equivFin.injective (Fin.ext hxy)
      rw [Subtype.mk.injEq] at this; rw [this]
    · intro j hj
      left
      rw [Finset.card_eq_one]
      let y := E.equivFin.symm ⟨j, hj⟩
      refine ⟨y.1, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxj⟩
        simp only [hx, dite_true] at hxj
        have : E.equivFin ⟨x, hx⟩ = ⟨j, hj⟩ := Fin.ext hxj
        rw [← Equiv.eq_symm_apply] at this
        exact congrArg Subtype.val this
      · rintro rfl
        refine ⟨y.2, ?_⟩
        simp only [y.2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply, y]
  | succ h ih =>
    intro E m hm hsum
    -- some class has at least 3 elements
    obtain ⟨i0, hi0⟩ : ∃ i0, 3 ≤ (E.filter (fun x => κ x = i0)).card := by
      by_contra hno
      push Not at hno
      have : ∑ i, (E.filter (fun x => κ x = i)).card / 3 = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.div_eq_of_lt (hno i)
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 <
      (E.filter (fun x => κ x = i0)).card)
    rw [Finset.mem_filter] at ha hb hc
    set R : Finset α := {a, b, c}
    have hR : R.card = 3 := by simp [R, Finset.card_insert_of_notMem, hab, hac, hbc]
    have hRE : R ⊆ E := by intro x hx; simp [R] at hx; rcases hx with rfl | rfl | rfl <;> tauto
    set E' := E \ R
    have hE' : E'.card + 3 = E.card := by
      rw [Finset.card_sdiff_of_subset hRE, hR]; have := Finset.card_le_card hRE; omega
    -- class sizes in E'
    have hcls : ∀ i, (E'.filter (fun x => κ x = i)).card + (if i = i0 then 3 else 0) =
        (E.filter (fun x => κ x = i)).card := by
      intro i
      have : E'.filter (fun x => κ x = i) = (E.filter (fun x => κ x = i)) \ R := by
        ext x; simp [E', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [this]
      split_ifs with hi
      · subst hi
        have hsub : R ⊆ E.filter (fun x => κ x = i) := by
          intro x hx; simp [R] at hx
          rcases hx with rfl | rfl | rfl <;> simp_all
        rw [Finset.card_sdiff_of_subset hsub, hR]
        have := Finset.card_le_card hsub; rw [hR] at this; omega
      · have hdis : Disjoint (E.filter (fun x => κ x = i)) R := by
          rw [Finset.disjoint_left]; intro x hx hxR
          simp [R] at hxR; rw [Finset.mem_filter] at hx
          rcases hxR with rfl | rfl | rfl
          · exact hi (hx.2.symm.trans ha.2)
          · exact hi (hx.2.symm.trans hb.2)
          · exact hi (hx.2.symm.trans hc.2)
        rw [Finset.sdiff_eq_self_of_disjoint hdis]; simp
    have hsum' : h ≤ ∑ i, (E'.filter (fun x => κ x = i)).card / 3 := by
      have hsplit : ∑ i, (E.filter (fun x => κ x = i)).card / 3 =
          ∑ i, (E'.filter (fun x => κ x = i)).card / 3 + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase (f := fun i => (E'.filter (fun x => κ x = i)).card / 3) _
            (Finset.mem_univ i0)]
        have h1 := hcls i0; rw [if_pos rfl] at h1
        have h2 : ∀ i ∈ univ.erase i0, (E.filter (fun x => κ x = i)).card / 3 =
            (E'.filter (fun x => κ x = i)).card / 3 := by
          intro i hi
          have := hcls i; rw [if_neg (Finset.ne_of_mem_erase hi), add_zero] at this; rw [this]
        rw [Finset.sum_congr rfl h2, ← h1]
        have : ((E'.filter (fun x => κ x = i0)).card + 3) / 3 =
            (E'.filter (fun x => κ x = i0)).card / 3 + 1 := by omega
        rw [this]; ring
      omega
    have hm1 : 1 ≤ m := by
      have : 3 * (h + 1) ≤ E.card := by
        have h3 : ∀ i, 3 * ((E.filter (fun x => κ x = i)).card / 3) ≤
            (E.filter (fun x => κ x = i)).card := fun i => Nat.mul_div_le _ _
        have hsumE : ∑ i, (E.filter (fun x => κ x = i)).card = E.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp
          · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx'; rw [Finset.mem_filter] at hx hx'; exact hij (hx.2.symm.trans hx'.2)
        calc 3 * (h + 1) ≤ 3 * ∑ i, (E.filter (fun x => κ x = i)).card / 3 := by omega
          _ = ∑ i, 3 * ((E.filter (fun x => κ x = i)).card / 3) := by rw [Finset.mul_sum]
          _ ≤ ∑ i, (E.filter (fun x => κ x = i)).card := Finset.sum_le_sum fun i _ => h3 i
          _ = E.card := hsumE
      omega
    obtain ⟨β', hβ'1, hβ'2, hβ'3⟩ := ih E' (m - 1) (by omega) hsum'
    refine ⟨fun x => if x ∈ R then m - 1 else β' x, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxR : x ∈ R
      · simp only [hxR, if_true]; omega
      · simp only [hxR, if_false]
        have := hβ'1 x (Finset.mem_sdiff.2 ⟨hx, hxR⟩); omega
    · intro x hx y hy hxy
      have hκR : ∀ z ∈ R, κ z = i0 := by
        intro z hz; simp [R] at hz; rcases hz with rfl | rfl | rfl
        · exact ha.2
        · exact hb.2
        · exact hc.2
      by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
      · rw [hκR x hxR, hκR y hyR]
      · simp only [hxR, hyR, if_true, if_false] at hxy
        have := hβ'1 y (Finset.mem_sdiff.2 ⟨hy, hyR⟩); omega
      · simp only [hxR, hyR, if_true, if_false] at hxy
        have := hβ'1 x (Finset.mem_sdiff.2 ⟨hx, hxR⟩); omega
      · simp only [hxR, hyR, if_false] at hxy
        exact hβ'2 x (Finset.mem_sdiff.2 ⟨hx, hxR⟩) y (Finset.mem_sdiff.2 ⟨hy, hyR⟩) hxy
    · intro j hj
      by_cases hjm : j = m - 1
      · right
        rw [← hR]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hxj⟩
          by_contra hxR
          simp only [hxR, if_false] at hxj
          have := hβ'1 x (Finset.mem_sdiff.2 ⟨hx, hxR⟩); omega
        · intro hxR; exact ⟨hRE hxR, by simp [hxR, hjm]⟩
      · have : E.filter (fun x => (if x ∈ R then m - 1 else β' x) = j) =
            E'.filter (fun x => β' x = j) := by
          ext x
          simp only [Finset.mem_filter, E', Finset.mem_sdiff]
          by_cases hxR : x ∈ R
          · simp only [hxR, if_true, not_true, and_false, false_and, iff_false]
            intro h; exact hjm h.2.symm
          · simp [hxR]
        rw [this]; exact hβ'3 j (by omega)

end TwoClique
-- ===== VKempe =====
-- standalone (Mathlib only); assembled by build_all.sh
/-!
Kempe-chain infrastructure for edge colourings given as symmetric "pair functions".
* `three_ends` : in a graph of maximum degree ≤ 2, three distinct vertices of degree ≤ 1 cannot be
  in one connected component.
* `kempe_swap` : swapping two colours on a set closed under edges of those two colours keeps the
  colouring proper, and swaps the missing colours inside the set.
-/
namespace OMA.H1

open SimpleGraph

/-- `c` is a proper edge colouring of `H` (as a pair function) -/
def ProperOn {V α : Type*} (H : SimpleGraph V) (c : V → V → α) : Prop :=
  ∀ v a b, H.Adj v a → H.Adj v b → c v a = c v b → a = b

/-- colour `γ` is missing at `v` -/
def Miss {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (v : V) (γ : α) : Prop :=
  ∀ u, H.Adj v u → c v u ≠ γ

theorem three_ends {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : ∀ v, K.degree v ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K.degree a ≤ 1) (hb : K.degree b ≤ 1) (hc : K.degree c ≤ 1)
    (h1 : K.Reachable a b) (h2 : K.Reachable a c) : False := by
  classical
  let C := K.connectedComponentMk a
  let T := C.toSimpleGraph
  have hT : T.Connected := C.connected_toSimpleGraph
  have hcard := hT.card_vert_le_card_edgeSet_add_one
  have hsum := T.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
  -- degrees in T are at most degrees in K
  have hdeg : ∀ x : C, T.degree x ≤ K.degree x.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) Subtype.val_injective.injOn
    simp only [Finset.mem_coe, mem_neighborFinset] at hu ⊢
    exact hu
  have ha' : a ∈ C := by
    show a ∈ C.supp; simp [C]
  have hb' : b ∈ C := by
    show b ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h1.symm
  have hc' : c ∈ C := by
    show c ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h2.symm
  let A : Finset C := {⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩}
  have hA : A.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hbc (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨hab, hac⟩
  have hle : ∑ x : C, T.degree x ≤ 2 * Fintype.card C - 3 := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ x ∈ A, T.degree x ≤ 3 := by
      have : ∀ x ∈ A, T.degree x ≤ 1 := by
        intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hdeg _).trans ha
        · exact (hdeg _).trans hb
        · exact (hdeg _).trans hc
      have := Finset.sum_le_sum this
      simpa [hA] using this
    have h2 : ∑ x ∈ Aᶜ, T.degree x ≤ 2 * Aᶜ.card := by
      have : ∀ x ∈ Aᶜ, T.degree x ≤ 2 := fun x _ => (hdeg x).trans (hK _)
      have := Finset.sum_le_sum this
      simpa [mul_comm] using this
    have h3 : Aᶜ.card = Fintype.card C - 3 := by
      rw [Finset.card_compl, hA]
    have h4 : 3 ≤ Fintype.card C := by
      rw [← hA]; exact Finset.card_le_univ _
    omega
  have h4 : 3 ≤ Fintype.card C := by
    rw [← hA]; exact Finset.card_le_univ _
  omega

/-- Kempe swap of colours `α, β` on a set `S` closed under `α/β`-coloured edges. -/
theorem kempe_swap {V α : Type*} [DecidableEq α] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α) (S : Set V)
    (hS : ∀ v u, v ∈ S → H.Adj v u → (c v u = a ∨ c v u = b) → u ∈ S) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn H c' ∧
      (∀ v u, v ∉ S → c' v u = c v u) ∧
      (∀ v, v ∉ S → ∀ γ, Miss H c' v γ ↔ Miss H c v γ) ∧
      (∀ v, v ∈ S → ∀ γ, Miss H c' v γ ↔ Miss H c v (Equiv.swap a b γ)) := by
  classical
  let σ := Equiv.swap a b
  let P : V → V → Prop := fun v u => (v ∈ S ∨ u ∈ S) ∧ H.Adj v u ∧ (c v u = a ∨ c v u = b)
  have hP : ∀ v u, P v u ↔ P u v := fun v u => by
    simp only [P, hs v u]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩⟩
  -- for an edge at v ∈ S, P holds iff the colour is a or b
  have hPin : ∀ v u, v ∈ S → H.Adj v u → (P v u ↔ (c v u = a ∨ c v u = b)) := fun v u hv h =>
    ⟨fun h' => h'.2.2, fun h' => ⟨Or.inl hv, h, h'⟩⟩
  have hPout : ∀ v u, v ∉ S → ¬ P v u := by
    rintro v u hv ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1
    · exact hv h1
    · exact hv (hS u v h1 h2.symm (by rw [hs]; exact h3))
  have hσab : ∀ γ, (γ = a ∨ γ = b) ↔ (σ γ = a ∨ σ γ = b) := by
    intro γ
    by_cases h1 : γ = a
    · subst h1; simp [σ]
    by_cases h2 : γ = b
    · subst h2; simp [σ]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  refine ⟨fun v u => if P v u then σ (c v u) else c v u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only
    by_cases h : P x y
    · rw [if_pos h, if_pos ((hP x y).1 h), hs]
    · rw [if_neg h, if_neg (fun h' => h ((hP x y).2 h')), hs]
  · intro v x y hx hy e
    simp only at e
    by_cases hv : v ∈ S
    · by_cases px : P v x <;> by_cases py : P v y
      · rw [if_pos px, if_pos py] at e; exact hp v x y hx hy (σ.injective e)
      · rw [if_pos px, if_neg py] at e
        have h1 := (hPin v x hv hx).1 px
        have h2 : ¬ (c v y = a ∨ c v y = b) := fun h => py ((hPin v y hv hy).2 h)
        exact absurd (e ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_pos py] at e
        have h1 := (hPin v y hv hy).1 py
        have h2 : ¬ (c v x = a ∨ c v x = b) := fun h => px ((hPin v x hv hx).2 h)
        exact absurd (e.symm ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_neg py] at e; exact hp v x y hx hy e
    · rw [if_neg (hPout v x hv), if_neg (hPout v y hv)] at e
      exact hp v x y hx hy e
  · intro v u hv; simp only [if_neg (hPout v u hv)]
  · intro v hv γ
    simp only [Miss, if_neg (hPout v _ hv)]
  · intro v hv γ
    simp only [Miss]
    refine forall_congr' (fun u => imp_congr_right (fun hu => ?_))
    by_cases pu : P v u
    · rw [if_pos pu]
      constructor
      · intro h h'; apply h; rw [h', Equiv.swap_apply_self]
      · intro h h'; apply h; rw [← h']; simp [σ]
    · rw [if_neg pu]
      have hab : ¬ (c v u = a ∨ c v u = b) := fun h => pu ((hPin v u hv hu).2 h)
      push Not at hab
      constructor
      · intro h h'
        apply h
        rw [h']
        by_cases h1 : γ = a
        · subst h1; exact absurd (by rw [h']; simp) hab.2
        by_cases h2 : γ = b
        · subst h2; exact absurd (by rw [h']; simp) hab.1
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro h h'
        apply h
        rw [← h', Equiv.swap_apply_of_ne_of_ne hab.1 hab.2]

end OMA.H1
-- ===== VFan =====
-- depends on LemmasKempe.lean (ProperOn, Miss); assembled by build_all.sh
/-!
Vizing fans: shifting a fan, adding an edge with a commonly missing colour.
-/
namespace OMA.H1

open SimpleGraph

lemma ProperOn.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} (h : ProperOn G c)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : ProperOn G' c :=
  fun v a b ha hb e => h v a b (hle _ _ ha) (hle _ _ hb) e

lemma Miss.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} {v : V} {γ : α}
    (h : Miss G c v γ) (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Miss G' c v γ :=
  fun u hu => h u (hle _ _ hu)

/-- a vertex of degree `< D` misses one of `D` colours -/
lemma exists_miss_of_degree_lt {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (c : V → V → Fin D) (v : V) (hv : H.degree v < D) :
    ∃ γ, Miss H c v γ := by
  classical
  by_contra h0
  have h : ∀ γ, ∃ u, H.Adj v u ∧ c v u = γ := by
    intro γ
    by_contra hc
    push Not at hc
    exact h0 ⟨γ, hc⟩
  have hsub : (Finset.univ : Finset (Fin D)) ⊆ (H.neighborFinset v).image (c v) := by
    intro γ _
    obtain ⟨u, hu, e⟩ := h γ
    exact Finset.mem_image.2 ⟨u, (mem_neighborFinset _ _ _).2 hu, e⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at this
  omega

/-- add an edge `uv` coloured with a colour missing at both ends -/
lemma add_edge_coloring {V α : Type*} [DecidableEq V] (G : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn G c) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (γ : α) (hu : Miss G c u γ) (hv : Miss G c v γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (G ⊔ edge u v) c' ∧
      (∀ x y, G.Adj x y → c' x y = c x y) := by
  classical
  let P : V → V → Prop := fun a b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  refine ⟨fun a b => if P a b then γ else c a b, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : P x y
    · have h' : P y x := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
      simp only [if_pos h, if_pos h']
    · have h' : ¬ P y x := fun h' => h (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P])
      simp only [if_neg h, if_neg h', hs]
  · intro x a b ha hb e
    simp only [sup_adj, edge_adj] at ha hb
    simp only at e
    -- P x a iff edge is the new one
    have hPa : P x a ↔ ¬ G.Adj x a := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases ha with ha | ha
        · exact absurd ha h
        · exact ha.1
    have hPb : P x b ↔ ¬ G.Adj x b := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases hb with hb | hb
        · exact absurd hb h
        · exact hb.1
    by_cases pa : P x a <;> by_cases pb : P x b
    · rcases pa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases pb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h2, h4]
      · exact absurd (h1.symm.trans h3) hne
      · exact absurd (h3.symm.trans h1) hne
      · rw [h2, h4]
    · rw [if_pos pa, if_neg pb] at e
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      rcases pa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e.symm (hu b hxb)
      · exact absurd e.symm (hv b hxb)
    · rw [if_neg pa, if_pos pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      rcases pb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e (hu a hxa)
      · exact absurd e (hv a hxa)
    · rw [if_neg pa, if_neg pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      exact hp x a b hxa hxb e
  · intro x y h
    have : ¬ P x y := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj h
      · exact hnadj h.symm
    simp only [if_neg this]

/-- data of a fan at `w` starting at the uncoloured neighbour `y` -/
structure IsFan {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (w y : V) (f : ℕ → V) (j : ℕ) :
    Prop where
  zero : f 0 = y
  adj : ∀ i, 1 ≤ i → i ≤ j → H.Adj w (f i)
  inj : ∀ i i', i ≤ j → i' ≤ j → f i = f i' → i = i'
  miss : ∀ i, 1 ≤ i → i ≤ j → Miss H c (f (i - 1)) (c w (f i))

lemma IsFan.init {V α : Type*} {H : SimpleGraph V} {c : V → V → α} {w y : V} {f : ℕ → V} {j : ℕ}
    (hf : IsFan H c w y f j) {i : ℕ} (hi : i ≤ j) : IsFan H c w y f i :=
  ⟨hf.zero, fun k h1 h2 => hf.adj k h1 (h2.trans hi), fun k k' h1 h2 e => hf.inj k k' (h1.trans hi)
    (h2.trans hi) e, fun k h1 h2 => hf.miss k h1 (h2.trans hi)⟩

/-- shifting a fan: recolour `w f_i` with the old colour of `w f_{i+1}` (i < j); the edge `w f_j`
becomes uncoloured. -/
theorem shift_open {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' ∧
      (∀ γ, Miss H c w γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' w γ) ∧
      (∀ γ, Miss H c (f j) γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' (f j) γ) := by
  classical
  have hfw : ∀ i, i ≤ j → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  let inF : V → Prop := fun b => ∃ i, i ≤ j ∧ f i = b
  let idx : V → ℕ := fun b => if h : inF b then Nat.find h else 0
  have hidx : ∀ i, i ≤ j → idx (f i) = i := by
    intro i hi
    have h : inF (f i) := ⟨i, hi, rfl⟩
    simp only [idx, dif_pos h]
    have := Nat.find_spec h
    exact hf.inj _ _ this.1 hi this.2
  have hfidx : ∀ b, inF b → f (idx b) = b ∧ idx b ≤ j := by
    intro b h
    simp only [idx, dif_pos h]
    exact ⟨(Nat.find_spec h).2, (Nat.find_spec h).1⟩
  let nc : V → α := fun b => c w (f (idx b + 1))
  let c' : V → V → α := fun a b =>
    if a = w ∧ inF b then nc b else if b = w ∧ inF a then nc a else c a b
  -- G'-adjacency
  let G' := (H ⊔ edge w y).deleteEdges {s(w, f j)}
  have hG' : ∀ a b, G'.Adj a b ↔ (H.Adj a b ∨ ((a = w ∧ b = y) ∨ (a = y ∧ b = w))) ∧
      ¬ ((a = w ∧ b = f j) ∨ (a = f j ∧ b = w)) := by
    intro a b
    simp only [G', deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
  have hyF : inF y := ⟨0, Nat.zero_le _, hf.zero⟩
  -- G' neighbours of v ≠ w which are not w are H-neighbours
  have hHadj : ∀ a b, G'.Adj a b → a ≠ w → b ≠ w → H.Adj a b := by
    intro a b h ha hb
    rcases ((hG' a b).1 h).1 with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h
    · exact absurd rfl ha
    · exact absurd rfl hb
  -- neighbours of w in G'
  have hwnb : ∀ x, G'.Adj w x → (inF x ∧ idx x < j) ∨ (¬ inF x ∧ H.Adj w x) := by
    intro x h
    obtain ⟨h1, h2⟩ := (hG' w x).1 h
    by_cases hx : inF x
    · left
      refine ⟨hx, ?_⟩
      obtain ⟨e1, e2⟩ := hfidx x hx
      rcases lt_or_eq_of_le e2 with h3 | h3
      · exact h3
      · exact absurd (Or.inl ⟨rfl, by rw [← e1, h3]⟩) h2
    · right
      refine ⟨hx, ?_⟩
      rcases h1 with h1 | ⟨-, rfl⟩ | ⟨h3, -⟩
      · exact h1
      · exact absurd hyF hx
      · exact absurd h3 hne
  have hnc_adj : ∀ x, inF x → idx x < j → H.Adj w (f (idx x + 1)) := fun x hx h =>
    hf.adj _ (by omega) (by omega)
  have hwF : ¬ inF w := fun ⟨i, hi, h⟩ => hfw i hi h
  have hc'w : ∀ x, c' w x = if inF x then nc x else c w x := by
    intro x
    by_cases hx : inF x
    · simp only [c', hx, true_and, if_true]
    · simp only [c', hx, hwF, and_false, if_false]
  have hc'v : ∀ v x, v ≠ w → x ≠ w → c' v x = c v x := by
    intro v x hv hx; simp [c', hv, hx]
  have hc'vw : ∀ v, v ≠ w → c' v w = if inF v then nc v else c v w := by
    intro v hv
    by_cases h : inF v <;> simp [c', hv, h]
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases ha : a = w <;> by_cases hb : b = w
    · subst ha; subst hb; rfl
    · subst ha; rw [hc'w, hc'vw b hb, hs a b]
    · subst hb; rw [hc'w, hc'vw a ha, hs a b]
    · rw [hc'v a b ha hb, hc'v b a hb ha, hs]
  · intro v a b ha hb e
    by_cases hv : v = w
    · subst hv
      rw [hc'w, hc'w] at e
      rcases hwnb a ha with ⟨fa, ia⟩ | ⟨fa, ha'⟩ <;> rcases hwnb b hb with ⟨fb, ib⟩ | ⟨fb, hb'⟩
      · rw [if_pos fa, if_pos fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) (hnc_adj b fb ib) e
        have := hf.inj _ _ (by omega) (by omega) this
        rw [← (hfidx a fa).1, ← (hfidx b fb).1]; congr 1; omega
      · rw [if_pos fa, if_neg fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) hb' e
        exact absurd ⟨_, by omega, this⟩ fb
      · rw [if_neg fa, if_pos fb] at e
        have := hp _ _ _ ha' (hnc_adj b fb ib) e
        exact absurd ⟨_, by omega, this.symm⟩ fa
      · rw [if_neg fa, if_neg fb] at e
        exact hp _ _ _ ha' hb' e
    · have hcol : ∀ x, G'.Adj v x → x ≠ w → c' v x = c v x ∧ H.Adj v x := fun x hx hxw =>
        ⟨hc'v v x hv hxw, hHadj v x hx hv hxw⟩
      by_cases haw : a = w <;> by_cases hbw : b = w
      · rw [haw, hbw]
      · -- edge v w and edge v b
        subst haw
        obtain ⟨e1, e2⟩ := hcol b hb hbw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v a).1 ha
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e.symm (hm b e2)
        · rw [if_neg hvF] at e
          have hva : H.Adj v a := by
            rcases ((hG' v a).1 ha).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ hva e2 e
      · subst hbw
        obtain ⟨e1, e2⟩ := hcol a ha haw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v b).1 hb
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e (hm a e2)
        · rw [if_neg hvF] at e
          have hvb : H.Adj v b := by
            rcases ((hG' v b).1 hb).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ e2 hvb e
      · obtain ⟨e1, e2⟩ := hcol a ha haw
        obtain ⟨e3, e4⟩ := hcol b hb hbw
        rw [e1, e3] at e
        exact hp _ _ _ e2 e4 e
  · intro γ hγ x hx
    rw [hc'w]
    rcases hwnb x hx with ⟨fx, ix⟩ | ⟨fx, hx'⟩
    · rw [if_pos fx]; exact hγ _ (hnc_adj x fx ix)
    · rw [if_neg fx]; exact hγ _ hx'
  · intro γ hγ x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact ((hG' _ _).1 hx).2 (Or.inr ⟨rfl, rfl⟩)
    rw [hc'v _ _ (hfw j le_rfl) hxw]
    exact hγ x (hHadj _ _ hx (hfw j le_rfl) hxw)

/-- shifting a fan and colouring the last edge with a colour missing at `w` and at `f j` -/
theorem shift_close {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) (γ : α) (hw : Miss H c w γ)
    (hj : Miss H c (f j) γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c' := by
  classical
  obtain ⟨c1, hs1, hp1, hw1, hj1⟩ := shift_open H c hs hp hwy hne hf
  have hfw : f j ≠ w := by
    intro h
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj j hpos le_rfl)
  obtain ⟨c2, hs2, hp2, -⟩ := add_edge_coloring _ c1 hs1 hp1 (Ne.symm hfw)
    (by simp [deleteEdges_adj]) γ (hw1 γ hw) (hj1 γ hj)
  refine ⟨c2, hs2, hp2.mono ?_⟩
  intro a b h
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h ⊢
  by_cases hab : (a = w ∧ b = f j) ∨ (a = f j ∧ b = w)
  · right
    refine ⟨hab, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Ne.symm hfw
    · exact hfw
  · left
    refine ⟨?_, hab⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h

end OMA.H1
-- ===== VVizing =====
-- depends on LemmasKempe.lean, LemmasFan.lean, LemmasDelete.lean; assembled by build_all.sh
/-!
Vizing's fan argument (Chetwynd–Hilton 1989, Lemma 1, edge form): if all degrees are `≤ D`,
`wy` is an edge and `w` has at most one neighbour of degree `D`, then a `D`-edge-colouring of
`G - wy` gives a `D`-edge-colouring of `G`.
-/
namespace OMA.H1

open SimpleGraph

/-- the `a/β`-subgraph of a pair colouring -/
def twoColGraph {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (a b : α) : SimpleGraph V where
  Adj p q := H.Adj p q ∧ (c p q = a ∨ c p q = b)
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [hs]; exact h.2⟩⟩
  loopless := ⟨fun p h => H.loopless.irrefl p h.1⟩

lemma twoColGraph_degree_le_one {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) (hv : Miss H c v a ∨ Miss H c v b) :
    (twoColGraph H c hs a b).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro p hp' q hq
  rw [mem_neighborFinset] at hp' hq
  simp only [twoColGraph] at hp' hq
  rcases hv with hv | hv
  · have e1 : c v p = b := hp'.2.resolve_left (hv p hp'.1)
    have e2 : c v q = b := hq.2.resolve_left (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)
  · have e1 : c v p = a := hp'.2.resolve_right (hv p hp'.1)
    have e2 : c v q = a := hq.2.resolve_right (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)

lemma twoColGraph_degree_le_two {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) :
    (twoColGraph H c hs a b).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (twoColGraph H c hs a b).neighborFinset v ⊆
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)) ∪
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)) := by
    intro p hp'
    rw [mem_neighborFinset] at hp'
    simp only [twoColGraph] at hp'
    rcases hp'.2 with h | h <;> simp [hp'.1, h]
  have h1 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have h2 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma fan_bound {V α : Type*} [Fintype V] {H : SimpleGraph V} {c : V → V → α} {w y : V}
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) : j < Fintype.card V := by
  classical
  have : (Finset.range (j + 1)).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
      (fun i hi i' hi' e => hf.inj i i' (by simp at hi; omega) (by simp at hi'; omega) e)
  simp at this; omega

/-- Vizing's fan lemma with (at most) one "bad" neighbour `z` of `w` that may miss no colour.
Either the colouring extends to `wy`, or `z` is a neighbour of `w` and after a fan shift the
uncoloured edge is `wz`. -/
theorem fan_lemma {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y z : V}
    (hwy : ¬ H.Adj w y) (hne : w ≠ y) (a : α) (ha : Miss H c w a)
    (hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ) :
    (∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c') ∨
    (H.Adj w z ∧ ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, z)}) c') := by
  classical
  let P : ℕ → Prop := fun j => ∃ f, IsFan H c w y f j ∧ ∀ i, 1 ≤ i → i ≤ j → f i ≠ z
  have hP0 : P 0 := ⟨fun _ => y, ⟨rfl, fun i h1 h2 => by omega, fun i i' h1 h2 _ => by omega,
    fun i h1 h2 => by omega⟩, fun i h1 h2 => by omega⟩
  let K := Nat.findGreatest P (Fintype.card V)
  have hPK : P K := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ P (K + 1) := by
    intro h
    obtain ⟨f, hf, hfz'⟩ := h
    have hb := fan_bound hf
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self K) (by omega) ⟨f, hf, hfz'⟩
  obtain ⟨f, hf, hfz⟩ := hPK
  have hfw : ∀ i, i ≤ K → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  -- case 1: some fan vertex misses a
  by_cases h1 : ∃ i, i ≤ K ∧ Miss H c (f i) a
  · obtain ⟨i, hi, hm⟩ := h1
    exact Or.inl (shift_close H c hs hp hwy hne (hf.init hi) a ha hm)
  push Not at h1
  obtain ⟨β, hβ⟩ : ∃ β, Miss H c (f K) β := by
    apply hmiss
    rcases Nat.eq_zero_or_pos K with h | h
    · left; rw [h, hf.zero]
    · right; exact ⟨hf.adj K h le_rfl, hfz K h le_rfl⟩
  -- case 2: β missing at w
  by_cases h2 : Miss H c w β
  · exact Or.inl (shift_close H c hs hp hwy hne hf β h2 hβ)
  obtain ⟨u, hu, hcu⟩ : ∃ u, H.Adj w u ∧ c w u = β := by
    by_contra h; push Not at h; exact h2 h
  -- extending the fan by u
  have hext : (∀ i, i ≤ K → f i ≠ u) →
      IsFan H c w y (fun i => if i = K + 1 then u else f i) (K + 1) := by
    intro hfu
    refine ⟨by simp [hf.zero], fun i h1 h2 => ?_, fun i i' h1 h2 e => ?_, fun i h1 h2 => ?_⟩
    · by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact hu
      · simp only [hi, if_false]; exact hf.adj i h1 (by omega)
    · by_cases hi : i = K + 1 <;> by_cases hi' : i' = K + 1
      · omega
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e.symm (hfu i' (by omega))
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e (hfu i (by omega))
      · simp only [hi, hi', if_false] at e; exact hf.inj i i' (by omega) (by omega) e
    · by_cases hi : i = K + 1
      · subst hi
        simp only [if_true, Nat.add_sub_cancel, show K ≠ K + 1 by omega, if_false, hcu]
        exact hβ
      · have : i - 1 ≠ K + 1 := by omega
        simp only [hi, this, if_false]
        exact hf.miss i h1 (by omega)
  by_cases hfu : ∀ i, i ≤ K → f i ≠ u
  · by_cases huz : u = z
    · -- case 3: the bad vertex
      subst huz
      right
      refine ⟨hu, ?_⟩
      obtain ⟨c', hs', hp', -⟩ := shift_open H c hs hp hwy hne (hext hfu)
      exact ⟨c', hs', by simpa using hp'⟩
    · -- case 5: the fan was not maximal
      exfalso
      apply hmax
      refine ⟨_, hext hfu, fun i h1 h2 => ?_⟩
      by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact huz
      · simp only [hi, if_false]; exact hfz i h1 (by omega)
  -- case 4: u = f j is in the fan: Kempe chain
  push Not at hfu
  obtain ⟨j, hjK, hju⟩ := hfu
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hf.zero] at hju; exact absurd (hju ▸ hu) hwy
    · exact h
  have hab : a ≠ β := fun h => ha u hu (hcu.trans h.symm)
  have hmj : Miss H c (f (j - 1)) β := by rw [← hcu, ← hju]; exact hf.miss j hj1 hjK
  let Kg := twoColGraph H c hs a β
  have hKdeg := twoColGraph_degree_le_two H c hs hp a β
  have hdw : Kg.degree w ≤ 1 := twoColGraph_degree_le_one H c hs hp a β w (Or.inl ha)
  have hdj : Kg.degree (f (j - 1)) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hmj)
  have hdK : Kg.degree (f K) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hβ)
  have hne1 : w ≠ f (j - 1) := fun h => hfw (j - 1) (by omega) h.symm
  have hne2 : w ≠ f K := fun h => hfw K le_rfl h.symm
  have hne3 : f (j - 1) ≠ f K := fun h => by have := hf.inj _ _ (by omega) le_rfl h; omega
  -- closedness of reachability sets
  have hclosed : ∀ x : V, ∀ v u, v ∈ {v | Kg.Reachable x v} → H.Adj v u → (c v u = a ∨ c v u = β) →
      u ∈ {v | Kg.Reachable x v} := by
    intro x v u hv h1 h2
    exact Reachable.trans hv (Adj.reachable (show Kg.Adj v u from ⟨h1, h2⟩))
  -- colours of fan edges other than j avoid a and β
  have hcol : ∀ i, 1 ≤ i → i ≤ K → i ≠ j → c w (f i) ≠ a ∧ c w (f i) ≠ β := by
    intro i h1 h2 hij
    refine ⟨ha _ (hf.adj i h1 h2), fun e => hij ?_⟩
    have := hp w _ _ (hf.adj i h1 h2) hu (e.trans hcu.symm)
    exact hf.inj i j h2 hjK (this.trans hju.symm)
  left
  by_cases hr : Kg.Reachable w (f (j - 1))
  · -- swap the chain at f K
    have hr2 : ¬ Kg.Reachable w (f K) := fun h =>
      three_ends Kg hKdeg hne1 hne2 hne3 hdw hdj hdK hr h
    let S := {v | Kg.Reachable (f K) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f K))
    have hwS : w ∉ S := fun h => hr2 h.symm
    have hjS : f (j - 1) ∉ S := fun h => hr2 (hr.trans h.symm)
    have hKS : f K ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f K := by
      refine ⟨hf.zero, hf.adj, hf.inj, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      by_cases hij : i = j
      · subst hij; exact (hmo _ hjS _).2 (hf.miss i h1 h2)
      · obtain ⟨n1, n2⟩ := hcol i h1 h2 hij
        by_cases hS : f (i - 1) ∈ S
        · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 h2
        · exact (hmo _ hS _).2 (hf.miss i h1 h2)
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hKS, Equiv.swap_apply_left]; exact hβ
  · -- swap the chain at f (j - 1)
    let S := {v | Kg.Reachable (f (j - 1)) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f (j - 1)))
    have hwS : w ∉ S := fun h => hr h.symm
    have hjS : f (j - 1) ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f (j - 1) := by
      refine ⟨hf.zero, fun i h1 h2 => hf.adj i h1 (by omega),
        fun i i' h1 h2 e => hf.inj i i' (by omega) (by omega) e, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      obtain ⟨n1, n2⟩ := hcol i h1 (by omega) (by omega)
      by_cases hS : f (i - 1) ∈ S
      · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 (by omega)
      · exact (hmo _ hS _).2 (hf.miss i h1 (by omega))
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hjS, Equiv.swap_apply_left]; exact hmj

end OMA.H1
-- ===== VPivot =====
-- depends on LemmasKempe, LemmasFan, LemmasVizing; assembled by build_all.sh
/-!
Graph-level forms of the fan lemma (CH Lemma 1) and the sequential edge-adding lemma.
`Colorable D G` : `G` has a proper `D`-edge-colouring, as a symmetric pair function.
-/
namespace OMA.H1

open SimpleGraph

def Colorable {V : Type*} (D : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin D, (∀ x y, c x y = c y x) ∧ ProperOn G c

lemma Colorable.mono {V : Type*} {D : ℕ} {G G' : SimpleGraph V} (h : Colorable D G)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Colorable D G' :=
  let ⟨c, hs, hp⟩ := h; ⟨c, hs, hp.mono hle⟩

lemma degree_le_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) (v : V) :
    G'.degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun u hu => by
    rw [mem_neighborFinset] at hu ⊢; exact hle _ _ hu)

lemma degree_lt_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) {v u : V} (h1 : G.Adj v u)
    (h2 : ¬ G'.Adj v u) : G'.degree v < G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨fun x hx => by rw [mem_neighborFinset] at hx ⊢; exact hle _ _ hx,
    fun h => h2 ?_⟩
  have := h ((mem_neighborFinset _ _ _).2 h1)
  rwa [mem_neighborFinset] at this

/-- CH Lemma 1 (edge form) / Vizing fan argument. -/
theorem colorable_of_pivot {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {w y : V} (hwy : G.Adj w y)
    (hstar : ∀ a b, G.Adj w a → G.Adj w b → G.degree a = D → G.degree b = D → a = b)
    (hC : Colorable D (G.deleteEdges {s(w, y)})) : Colorable D G := by
  classical
  obtain ⟨c, hs, hp⟩ := hC
  set H := G.deleteEdges {s(w, y)}
  have hHG : ∀ a b, H.Adj a b → G.Adj a b := fun a b h => h.1
  have hne : w ≠ y := G.ne_of_adj hwy
  have hHwy : ¬ H.Adj w y := by simp [H]
  have hback : ∀ (H' : SimpleGraph V) (x : V), (∀ a b, G.Adj a b → ¬ (s(a, b) = s(w, x)) →
      H'.Adj a b) → G.Adj w x → ∀ a b, G.Adj a b → (H' ⊔ edge w x).Adj a b := by
    intro H' x h hx a b hab
    by_cases e : s(a, b) = s(w, x)
    · right
      rw [edge_adj]
      refine ⟨?_, G.ne_of_adj hab⟩
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · left; exact h a b hab e
  have hdw : H.degree w < D := (degree_lt_of_sub hHG hwy hHwy).trans_le (hD w)
  have hdy : H.degree y < D := (degree_lt_of_sub hHG hwy.symm (fun h => hHwy h.symm)).trans_le (hD y)
  obtain ⟨a, ha⟩ := exists_miss_of_degree_lt H c w hdw
  by_cases hz : ∃ z, G.Adj w z ∧ z ≠ y ∧ G.degree z = D
  · obtain ⟨z, hwz, hzy, hzD⟩ := hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        have : G.degree v ≠ D := fun e => h2 (hstar v z (hHG _ _ h1) hwz e hzD)
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) this)
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨-, c', hs', hp'⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · -- the uncoloured edge is now wz
      set H' := (H ⊔ edge w y).deleteEdges {s(w, z)}
      let _ : DecidableRel H'.Adj := Classical.decRel _
      have hH'adj : ∀ a b, H'.Adj a b ↔ G.Adj a b ∧ ¬ s(a, b) = s(w, z) := by
        intro a b
        simp only [H', H, deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
          · exact ⟨h1.1, h2⟩
          · refine ⟨?_, h2⟩
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwy
            · exact hwy.symm
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases e : s(a, b) = s(w, y)
          · right
            refine ⟨?_, G.ne_of_adj h1⟩
            rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl ⟨e1, e2⟩
            · exact Or.inr ⟨e1, e2⟩
          · exact Or.inl ⟨h1, e⟩
      have hH'G : ∀ a b, H'.Adj a b → G.Adj a b := fun a b h => ((hH'adj a b).1 h).1
      have hH'wz : ¬ H'.Adj w z := fun h => ((hH'adj w z).1 h).2 rfl
      have hwz' : w ≠ z := G.ne_of_adj hwz
      have hdw' : H'.degree w < D := (degree_lt_of_sub hH'G hwz hH'wz).trans_le (hD w)
      have hdz' : H'.degree z < D :=
        (degree_lt_of_sub hH'G hwz.symm (fun h => hH'wz h.symm)).trans_le (hD z)
      obtain ⟨a', ha'⟩ := exists_miss_of_degree_lt H' c' w hdw'
      have hmiss' : ∀ v, (v = z ∨ (H'.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H' c' v γ := by
        rintro v (rfl | ⟨h1, h2⟩)
        · exact exists_miss_of_degree_lt H' c' v hdz'
        · apply exists_miss_of_degree_lt H' c' v
          have : G.degree v ≠ D := fun e => h2 (hstar v z (hH'G _ _ h1) hwz e hzD)
          exact (degree_le_of_sub hH'G v).trans_lt (lt_of_le_of_ne (hD v) this)
      rcases fan_lemma H' c' hs' hp' hH'wz hwz' a' ha' hmiss' with ⟨c'', hs'', hp''⟩ | ⟨h, -⟩
      · exact ⟨c'', hs'', hp''.mono (hback H' z (fun a b h e => (hH'adj a b).2 ⟨h, e⟩) hwz)⟩
      · exact absurd h hH'wz
  · push Not at hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ y)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) (hz v (hHG _ _ h1) h2))
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨h, -⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · exact absurd h hHwy

end OMA.H1
-- ===== VThm =====

namespace OMA.H1

open SimpleGraph

/-- Vizing's theorem: maximum degree `≤ D` ⇒ proper `(D+1)`-edge-colouring. -/
theorem vizing {V : Type*} [Fintype V] [DecidableEq V] (D : ℕ) :
    ∀ m (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = m →
      (∀ v, G.degree v ≤ D) → Colorable (D + 1) G := by
  intro m
  induction m with
  | zero =>
    intro G _ hm _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun v a b ha _ _ => ?_⟩
    have : s(v, a) ∈ G.edgeFinset := by simpa using ha
    rw [Finset.card_eq_zero.1 hm] at this
    exact absurd this (Finset.notMem_empty _)
  | succ m ih =>
    intro G _ hm hD
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < G.edgeFinset.card)
    induction e using Sym2.ind with
    | _ w y =>
    have hwy : G.Adj w y := by simpa using he
    set G' := G.deleteEdges {s(w, y)}
    have hm' : G'.edgeFinset.card = m := by
      have : G'.edgeFinset = G.edgeFinset.erase s(w, y) := by
        ext e; simp [G', Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem he, hm]; rfl
    have hD' : ∀ v, G'.degree v ≤ D := fun v =>
      (degree_le_of_sub (G := G) (G' := G') (fun a b (h : G'.Adj a b) => h.1) v).trans (hD v)
    have hC := ih G' hm' hD'
    exact colorable_of_pivot G (fun v => (hD v).trans (Nat.le_succ D)) hwy
      (fun a b _ _ ha _ => absurd ha (by have := hD a; omega)) hC

end OMA.H1
-- ===== Main =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma card_cross_eq (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) :
    ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card = ∑ a ∈ A, (Aᶜ.filter (G.Adj a)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

lemma card_cross_eq' (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) :
    ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ b ∈ Aᶜ, ((Aᶜ)ᶜ.filter (G.Adj b)).card := by
  rw [Finset.card_filter, Finset.sum_product_right, compl_compl]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [G.adj_comm]

/-- The near-two-clique theorem (Corollary T' of CONJD.md, slack ≤ (n−3)/2), as a pair colouring. -/
theorem two_clique_pair (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ} (hodd : Odd n)
    (hreg : G.IsRegularOfDegree n) (hW : Fintype.card W = 2 * n) (A : Finset W) (hA : A.card = n)
    (hcut : 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 * n - 3) :
    ∃ c : W → W → Fin n, (∀ x y, c x y = c y x) ∧
      ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z := by
  classical
  have hn : 0 < n := hodd.pos
  set B := Aᶜ with hBdef
  have hB : B.card = n := by rw [Finset.card_compl, hW, hA]; omega
  set E := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) with hEdef
  have hEA : E.card = n + NS G A := by rw [card_cross_eq, sum_cross_deg G hreg hA]
  have hEB : E.card = n + NS G B := by
    rw [card_cross_eq', sum_cross_deg G hreg hB]
  obtain ⟨h, hh⟩ := NS_even G A
  have hN : NS G A = 2 * h := by omega
  have hNB : NS G B = 2 * h := by omega
  have hn4 : 4 * h + 3 ≤ n := by omega
  -- the cross graph and its Vizing colouring
  let C : SimpleGraph W :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ A ↔ y ∉ A)
      symm := ⟨fun x y hxy => ⟨hxy.1.symm, by tauto⟩⟩
      loopless := ⟨fun x hx => G.irrefl hx.1⟩ }
  have hCdeg : ∀ x, C.degree x ≤ h + 1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hx : x ∈ A
    · have : C.neighborFinset x = B.filter (G.Adj x) := by
        ext y; simp [C, hx, hBdef]; tauto
      rw [this, cross_deg G hreg hA hx]
      have := nd_le_half G hx; omega
    · have hxB : x ∈ B := Finset.mem_compl.2 hx
      have : C.neighborFinset x = Bᶜ.filter (G.Adj x) := by
        ext y; simp [C, hx, hBdef]; tauto
      rw [this, cross_deg G hreg hB hxB]
      have := nd_le_half G hxB; omega
  obtain ⟨cV, hVs, hVp⟩ := OMA.H1.vizing (h + 1) _ C rfl hCdeg
  let κ : W × W → Fin (h + 1 + 1) := fun p => cV p.1 p.2
  -- enough triples inside the Vizing classes
  have hsplit : h ≤ ∑ i, (E.filter (fun p => κ p = i)).card / 3 := by
    have hsumE : ∑ i, (E.filter (fun p => κ p = i)).card = E.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
        intro p hp hp'; rw [Finset.mem_filter] at hp hp'; exact hij (hp.2.symm.trans hp'.2)
    have h3 : ∀ i, (E.filter (fun p => κ p = i)).card ≤
        3 * ((E.filter (fun p => κ p = i)).card / 3) + 2 := fun i => by omega
    have h4 : E.card ≤ 3 * ∑ i, (E.filter (fun p => κ p = i)).card / 3 + 2 * (h + 2) := by
      calc E.card = ∑ i, (E.filter (fun p => κ p = i)).card := hsumE.symm
        _ ≤ ∑ i : Fin (h + 1 + 1), (3 * ((E.filter (fun p => κ p = i)).card / 3) + 2) :=
            Finset.sum_le_sum fun i _ => h3 i
        _ = 3 * ∑ i, (E.filter (fun p => κ p = i)).card / 3 + 2 * (h + 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · omega
    · omega
  obtain ⟨β, hβ1, hβ2, hβ3⟩ := split_triples κ h E n (by omega) hsplit
  let col : W × W → Fin n := fun p => if hp : β p < n then ⟨β p, hp⟩ else ⟨0, hn⟩
  have hcol : ∀ p ∈ E, (col p).val = β p := fun p hp => by simp [col, hβ1 p hp]
  let χ : W → W → Fin n := fun x y => if x ∈ A then col (x, y) else col (y, x)
  have hmemE : ∀ a b, a ∈ A → b ∉ A → G.Adj a b → (a, b) ∈ E := fun a b ha hb hab => by
    simp [hEdef, ha, hBdef, hb, hab]
  -- properness of the boundary colouring at both ends
  have hPA : ∀ x ∈ A, ∀ y ∉ A, ∀ y' ∉ A, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y' := by
    intro x hx y hy y' hy' hxy hxy' h
    simp only [χ, hx, if_true] at h
    have e1 := hmemE x y hx hy hxy; have e2 := hmemE x y' hx hy' hxy'
    have hb : β (x, y) = β (x, y') := by rw [← hcol _ e1, ← hcol _ e2, h]
    have hk := hβ2 _ e1 _ e2 hb
    exact hVp x y y' ⟨hxy, by tauto⟩ ⟨hxy', by tauto⟩ hk
  have hPB : ∀ x ∈ B, ∀ y ∉ B, ∀ y' ∉ B, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y' := by
    intro x hx y hy y' hy' hxy hxy' h
    have hxA : x ∉ A := Finset.mem_compl.1 hx
    have hyA : y ∈ A := by simpa [hBdef] using hy
    have hyA' : y' ∈ A := by simpa [hBdef] using hy'
    simp only [χ, hxA, if_false] at h
    have e1 := hmemE y x hyA hxA hxy.symm; have e2 := hmemE y' x hyA' hxA hxy'.symm
    have hb : β (y, x) = β (y', x) := by rw [← hcol _ e1, ← hcol _ e2, h]
    have hk : cV y x = cV y' x := hβ2 _ e1 _ e2 hb
    rw [hVs y x, hVs y' x] at hk
    exact hVp x y y' ⟨hxy, by tauto⟩ ⟨hxy', by tauto⟩ hk
  -- colour classes have size 1 or 3, seen from either side
  have hfib : ∀ γ : Fin n, (E.filter (fun p => col p = γ)).card = 1 ∨
      (E.filter (fun p => col p = γ)).card = 3 := by
    intro γ
    have : E.filter (fun p => col p = γ) = E.filter (fun p => β p = γ.val) :=
      Finset.filter_congr fun p hp => by rw [← hcol p hp]; exact Fin.val_inj.symm
    rw [this]; exact hβ3 γ.val γ.isLt
  have hclsA : ∀ γ, (A.filter (fun x => ∃ y ∉ A, G.Adj x y ∧ χ x y = γ)).card = 1 ∨
      (A.filter (fun x => ∃ y ∉ A, G.Adj x y ∧ χ x y = γ)).card = 3 := by
    intro γ
    have : A.filter (fun x => ∃ y ∉ A, G.Adj x y ∧ χ x y = γ) =
        (E.filter (fun p => col p = γ)).image Prod.fst := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, hEdef, Finset.mem_product, hBdef,
        Finset.mem_compl, χ]
      constructor
      · rintro ⟨hx, y, hy, hxy, h⟩
        simp only [hx, if_true] at h
        exact ⟨(x, y), ⟨⟨⟨hx, hy⟩, hxy⟩, h⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hab⟩, h⟩, rfl⟩
        exact ⟨ha, b, hb, hab, by simp only [ha, if_true]; exact h⟩
    rw [this, Finset.card_image_of_injOn]
    · exact hfib γ
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (hfst : a = a')
      subst hfst
      simp only [Finset.mem_coe, Finset.mem_filter, hEdef, Finset.mem_product, hBdef,
        Finset.mem_compl] at hp hp'
      have := hPA a hp.1.1.1 b hp.1.1.2 b' hp'.1.1.2 hp.1.2 hp'.1.2
        (by simp only [χ, hp.1.1.1, if_true]; rw [hp.2, hp'.2])
      rw [this]
  have hclsB : ∀ γ, (B.filter (fun x => ∃ y ∉ B, G.Adj x y ∧ χ x y = γ)).card = 1 ∨
      (B.filter (fun x => ∃ y ∉ B, G.Adj x y ∧ χ x y = γ)).card = 3 := by
    intro γ
    have : B.filter (fun x => ∃ y ∉ B, G.Adj x y ∧ χ x y = γ) =
        (E.filter (fun p => col p = γ)).image Prod.snd := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, hEdef, Finset.mem_product, hBdef,
        Finset.mem_compl, χ, not_not]
      constructor
      · rintro ⟨hx, y, hy, hxy, h⟩
        simp only [hx, if_false] at h
        exact ⟨(y, x), ⟨⟨⟨hy, hx⟩, hxy.symm⟩, h⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hab⟩, h⟩, rfl⟩
        exact ⟨hb, a, ha, hab.symm, by simp only [hb, if_false]; exact h⟩
    rw [this, Finset.card_image_of_injOn]
    · exact hfib γ
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (hsnd : b = b')
      subst hsnd
      simp only [Finset.mem_coe, Finset.mem_filter, hEdef, Finset.mem_product, hBdef,
        Finset.mem_compl] at hp hp'
      have := hPB b (Finset.mem_compl.2 hp.1.1.2) a (by simpa [hBdef] using hp.1.1.1)
        a' (by simpa [hBdef] using hp'.1.1.1) hp.1.2.symm hp'.1.2.symm
        (by simp only [χ, hp.1.1.2, if_false]; rw [hp.2, hp'.2])
      rw [this]
  obtain ⟨cA, hAs, hAp, hAd⟩ := side_apply G hodd hreg A hA χ hPA hclsA (by omega)
  obtain ⟨cB, hBs, hBp, hBd⟩ := side_apply G hodd hreg B hB χ hPB hclsB (by omega)
  have hχs : ∀ x y, (x ∈ A ↔ y ∉ A) → χ x y = χ y x := by
    intro x y hxy
    by_cases hx : x ∈ A
    · have hy : y ∉ A := hxy.1 hx; simp [χ, hx, hy]
    · have hy : y ∈ A := by by_contra hy; exact hx (hxy.2 hy)
      simp [χ, hx, hy]
  refine ⟨fun x y => if x ∈ A then (if y ∈ A then cA x y else χ x y)
      else (if y ∈ A then χ x y else cB x y), ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, if_true, if_false]
    · exact hAs x y
    · exact hχs x y (by tauto)
    · exact hχs x y (by tauto)
    · exact hBs x y
  · intro v y z hvy hvz h
    by_cases hv : v ∈ A
    · simp only [hv, if_true] at h
      by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp only [hy, hz, if_true, if_false] at h
      · exact hAp v hv y hy z hz hvy hvz h
      · exact absurd h (hAd v hv y hy hvy z hz hvz)
      · exact absurd h.symm (hAd v hv z hz hvz y hy hvy)
      · exact hPA v hv y hy z hz hvy hvz h
    · have hvB : v ∈ B := Finset.mem_compl.2 hv
      simp only [hv, if_false] at h
      by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp only [hy, hz, if_true, if_false] at h
      · exact hPB v hvB y (by simpa [hBdef] using hy) z (by simpa [hBdef] using hz) hvy hvz h
      · exact absurd h.symm (hBd v hvB z (Finset.mem_compl.2 hz) hvz y
          (by simpa [hBdef] using hy) hvy)
      · exact absurd h (hBd v hvB y (Finset.mem_compl.2 hy) hvy z
          (by simpa [hBdef] using hz) hvz)
      · exact hBp v hvB y (Finset.mem_compl.2 hy) z (Finset.mem_compl.2 hz) hvy hvz h

end TwoClique
-- ===== Final =====

namespace TwoClique

open SimpleGraph

lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

/-- The near-two-clique case of the threshold 1-factorization conjecture, n odd: an n-regular graph
on 2n vertices with a balanced cut A | Aᶜ crossed by at most (3n - 3)/2 edges (i.e. an odd cut of
slack at most (n - 3)/2) is class 1. -/
theorem two_clique : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 * n - 3 →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n hodd _ G _ hreg A hA hcut
  obtain ⟨c, hs, hc⟩ := two_clique_pair G hodd hreg (by simp) A hA hcut
  exact coloring_of_pair' G c hs hc

end TwoClique

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R1.H1 := TwoClique.two_clique
