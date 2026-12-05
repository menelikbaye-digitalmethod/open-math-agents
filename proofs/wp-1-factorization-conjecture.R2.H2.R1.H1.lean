import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1

-- Step H1 of wp-1-factorization-conjecture.R2.H2.R1: the even-split case (n even).
-- Credit: @PandaWill
-- Proof: pair the cross edges (pairing lemma), one colour per pair; each side then has prescribed
-- missing sets with every colour missing at an even number of vertices and no holes at untouched
-- vertices; a greedy colouring of the touched vertices plus a detachment argument (Hall's theorem
-- from integer weights) completes each side. Shared with the R2.H1.R1.H1 proof (odd n).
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

omit [Fintype V] [DecidableEq V] in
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

omit [Fintype V] in
lemma upd_symm {c : V → V → Fin n} (hs : ∀ x y, c x y = c y x) (u : V) (g : V → Fin n) :
    ∀ x y, upd c u g x y = upd c u g y x := by
  intro x y
  unfold upd
  by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy, hs x y]

omit [Fintype V] in
lemma upd_of_ne {c : V → V → Fin n} {u x y : V} {g : V → Fin n} (hx : x ≠ u) (hy : y ≠ u) :
    upd c u g x y = c x y := by
  simp [upd, hx, hy]

omit [Fintype V] in
lemma upd_left (c : V → V → Fin n) (u y : V) (g : V → Fin n) : upd c u g u y = g y := by
  simp [upd]

omit [Fintype V] in
lemma upd_right (c : V → V → Fin n) {u x : V} (g : V → Fin n) (hx : x ≠ u) :
    upd c u g x u = g x := by
  simp [upd, hx]

omit [Fintype V] in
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

omit [Fintype V] in
lemma seen_upd_self (F : SimpleGraph V) [DecidableRel F.Adj] {S : Finset V} {c : V → V → Fin n}
    {u : V} (g : V → Fin n) (hadj : ∀ w ∈ S, F.Adj u w) :
    seen F (insert u S) (upd c u g) u = S.image g := by
  unfold seen
  rw [Finset.filter_insert, if_neg (F.irrefl)]
  rw [Finset.filter_true_of_mem hadj]
  exact Finset.image_congr fun w _ => upd_left c u w g

omit [Fintype V] in
lemma need_upd_of_mem (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} {u v : V} (g : V → Fin n) (hu : u ∉ S) (hv : v ∈ S)
    (hadj : F.Adj v u) :
    need F P (insert u S) (upd c u g) v = (need F P S c v).erase (g v) := by
  unfold need
  rw [seen_upd_of_mem F g hu hv hadj]
  ext γ; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

omit [Fintype V] in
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
-- ===== Place2 =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] [DecidableEq V] in
lemma card_filter_erase_miss (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin n))
    {S : Finset V} {c : V → V → Fin n} (g : V → Fin n) {γ : Fin n} (hγ : γ ∉ S.image g) :
    (S.filter (fun v => γ ∈ (need F P S c v).erase (g v))).card = acnt F P S c γ := by
  unfold acnt
  congr 1
  refine Finset.filter_congr fun v hv => ?_
  rw [Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => hγ (Finset.mem_image.2 ⟨v, hv, h'.symm⟩), h⟩⟩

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
-- ===== Count =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- number of non-neighbours of `x` inside the side `S` -/
def nd (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) : ℕ :=
  ((S.erase x).filter (fun y => ¬ G.Adj x y)).card

/-- twice the number of non-edges inside `S` -/
def NS (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) : ℕ := ∑ x ∈ S, nd G S x

omit [Fintype W] in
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

omit [Fintype W] in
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

omit [Fintype W] in
lemma touched_le (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) :
    (S.filter (fun x => 0 < nd G S x)).card ≤ NS G S := by
  unfold NS
  calc (S.filter (fun x => 0 < nd G S x)).card ≤ ∑ x ∈ S.filter (fun x => 0 < nd G S x), nd G S x := by
        have := Finset.card_nsmul_le_sum (S.filter (fun x => 0 < nd G S x)) (nd G S) 1
          (fun x hx => (Finset.mem_filter.1 hx).2)
        simpa using this
    _ ≤ ∑ x ∈ S, nd G S x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end TwoClique
-- ===== E0Shared =====

/-! Lemmas shared with the odd case (copied verbatim from Init, Main, SideApply, Final). -/

open Finset

namespace TwoClique

section
variable {V : Type*} [Fintype V] [DecidableEq V]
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

end

section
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

omit [Fintype W] [DecidableEq W] in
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

end

open SimpleGraph in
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

end TwoClique
-- ===== E1Match =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- invariant of the detachment for the even case: unplaced vertices miss nothing -/
structure InvE (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin q)) (S : Finset V)
    (c : V → V → Fin q) : Prop where
  symm : ∀ x y, c x y = c y x
  proper : ∀ v ∈ S, ∀ w ∈ S, ∀ w' ∈ S, F.Adj v w → F.Adj v w' → c v w = c v w' → w = w'
  avoid : ∀ v ∈ S, ∀ w ∈ S, F.Adj v w → c v w ∉ P v
  uadj : ∀ u ∉ S, ∀ x, x ≠ u → F.Adj u x
  empty : ∀ u ∉ S, P u = ∅
  needcard : ∀ v ∈ S, (need F P S c v).card = Sᶜ.card
  bal : ∀ γ, acnt F P S c γ ≤ Sᶜ.card
  par : ∀ γ, Even (Sᶜ.card - acnt F P S c γ)

/-- slot matching, even case: placed vertices and `k - 1` group slots, `q = |V| - 1` colours -/
theorem exists_slot_matchingE (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin q))
    (S : Finset V) (c : V → V → Fin q) (hV : Fintype.card V = q + 1) (hI : InvE F P S c)
    (hk : 0 < Sᶜ.card) :
    ∃ f : {v // v ∈ S} ⊕ Fin (Sᶜ.card - 1) → Fin q, Function.Bijective f ∧
      (∀ v : {v // v ∈ S}, f (Sum.inl v) ∈ need F P S c v) ∧
      (∀ j, acnt F P S c (f (Sum.inr j)) + 2 ≤ Sᶜ.card) := by
  classical
  set k := Sᶜ.card with hkdef
  have hn : q + 1 = S.card + k := by
    rw [hkdef, Finset.card_compl, hV]
    have : S.card ≤ q + 1 := hV ▸ Finset.card_le_univ S
    omega
  set a := acnt F P S c
  have hap : ∀ γ, a γ ≤ k := hI.bal
  let e : ℕ := if 2 ≤ k then k - 1 else 1
  have he : 0 < e := by simp only [e]; split_ifs <;> omega
  let t : {v // v ∈ S} ⊕ Fin (k - 1) → Finset (Fin q) := fun i => match i with
    | Sum.inl v => need F P S c v
    | Sum.inr _ => univ.filter (fun γ => a γ + 2 ≤ k)
  let w : {v // v ∈ S} ⊕ Fin (k - 1) → Fin q → ℕ := fun i γ => match i with
    | Sum.inl v => if γ ∈ need F P S c v then e else 0
    | Sum.inr _ => k - a γ
  have hsa : ∑ γ, a γ = S.card * k := by
    rw [sum_acnt]
    rw [Finset.sum_congr rfl fun v hv => hI.needcard v hv, Finset.sum_const, smul_eq_mul]
  have hrow : ∀ i, ∑ γ, w i γ = e * k := by
    rintro (v | j)
    · simp only [w]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        hI.needcard v v.2, mul_comm]
    · simp only [w]
      have hk2 : 2 ≤ k := by have := j.isLt; omega
      have h1 := sum_tsub_const (fun γ => a γ) k hap
      rw [hsa, Fintype.card_fin] at h1
      simp only [e, if_pos hk2]
      have h2 : q * k = S.card * k + (k - 1) * k := by
        have : q = S.card + (k - 1) := by omega
        rw [this]; ring
      linarith
  have hcol : ∀ γ, ∑ i, w i γ ≤ e * k := by
    intro γ
    rw [Fintype.sum_sum_type]
    have h1 : ∑ v : {v // v ∈ S}, w (Sum.inl v) γ = e * a γ := by
      simp only [w]
      rw [Finset.sum_coe_sort S (fun v => if γ ∈ need F P S c v then e else 0),
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    have h2 : ∑ j : Fin (k - 1), w (Sum.inr j) γ = (k - 1) * (k - a γ) := by
      simp only [w]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h1, h2]
    have := hap γ
    simp only [e]
    split_ifs with hk2
    · have h3 : (k - 1) * a γ + (k - 1) * (k - a γ) = (k - 1) * k := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' this]
      linarith
    · have hk1 : k = 1 := by omega
      rw [hk1] at this ⊢
      simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
      omega
  have hsupp : ∀ i γ, 0 < w i γ → γ ∈ t i := by
    rintro (v | j) γ hpos
    · simp only [w] at hpos
      simp only [t]
      by_contra h; simp [h] at hpos
    · simp only [w] at hpos
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨r, hr⟩ := hI.par γ
      have hb := hI.bal γ
      dsimp only [a] at hpos ⊢
      omega
  obtain ⟨f, hfi, hft⟩ := hall_of_weights t w (e * k) (Nat.mul_pos he hk) hrow hcol hsupp
  have hcard : Fintype.card ({v // v ∈ S} ⊕ Fin (k - 1)) = Fintype.card (Fin q) := by
    simp [Fintype.card_sum]; omega
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, hcard⟩, fun v => hft (Sum.inl v),
    fun j => ?_⟩
  have := hft (Sum.inr j)
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

end TwoClique
-- ===== E2Place =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- One detachment step, even case: place any unplaced vertex. -/
theorem place_oneE (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin q))
    (S : Finset V) (c : V → V → Fin q) (hV : Fintype.card V = q + 1) (hI : InvE F P S c)
    (hk : 0 < Sᶜ.card) :
    ∃ u ∉ S, ∃ c' : V → V → Fin q, (∀ v ∈ S, ∀ w ∈ S, c' v w = c v w) ∧
      InvE F P (insert u S) c' := by
  classical
  obtain ⟨f, hfb, hfin, hgrp⟩ := exists_slot_matchingE F P S c hV hI hk
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hk
  have huS : u ∉ S := Finset.mem_compl.1 hu
  have hPu : P u = ∅ := hI.empty u huS
  let g : V → Fin q := fun y => if h : y ∈ S then f (Sum.inl ⟨y, h⟩) else c y y
  have hg : ∀ v (hv : v ∈ S), g v = f (Sum.inl ⟨v, hv⟩) := fun v hv => by simp [g, hv]
  have hg_need : ∀ v ∈ S, g v ∈ need F P S c v := fun v hv => by rw [hg v hv]; exact hfin ⟨v, hv⟩
  have hg_inj : ∀ v ∈ S, ∀ w ∈ S, g v = g w → v = w := by
    intro v hv w hw h
    rw [hg v hv, hg w hw] at h
    have := hfb.1 h
    simpa using this
  have hne : ∀ w ∈ S, w ≠ u := fun w hw h => huS (h ▸ hw)
  have hadju : ∀ w ∈ S, F.Adj u w := fun w hw => hI.uadj u huS w (hne w hw)
  have hadjv : ∀ v ∈ S, F.Adj v u := fun v hv => (hadju v hv).symm
  have hneedv : ∀ v ∈ S, need F P (insert u S) (upd c u g) v = (need F P S c v).erase (g v) :=
    fun v hv => need_upd_of_mem F P g huS hv (hadjv v hv)
  have hneedu : need F P (insert u S) (upd c u g) u = (univ \ P u) \ S.image g :=
    need_upd_self F P g hadju
  have hkc : (insert u S)ᶜ.card + 1 = Sᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem huS]
    have : S.card + 1 ≤ Fintype.card V := by
      rw [← Finset.card_insert_of_notMem huS]; exact Finset.card_le_univ _
    omega
  have himg : (S.image g).card = S.card := Finset.card_image_of_injOn fun v hv w hw h =>
    hg_inj v hv w hw h
  have hnS : q + 1 = S.card + Sᶜ.card := by
    rw [Finset.card_compl, hV]; have := hV ▸ Finset.card_le_univ S; omega
  have hcount : ∀ γ, (acnt F P (insert u S) (upd c u g) γ + 1 = acnt F P S c γ) ∨
      (acnt F P (insert u S) (upd c u g) γ = acnt F P S c γ + 1 ∧
        acnt F P S c γ + 2 ≤ Sᶜ.card) := by
    intro γ
    have hA := acnt_upd F P (c := c) g huS hadjv hadju γ
    obtain ⟨qq, rfl⟩ := hfb.2 γ
    rcases qq with ⟨v0, hv0⟩ | j
    · left
      rw [← hg v0 hv0] at hA ⊢
      have hin : g v0 ∈ S.image g := Finset.mem_image.2 ⟨v0, hv0, rfl⟩
      rw [if_neg (fun h => (Finset.mem_sdiff.1 h).2 hin)] at hA
      have := card_filter_erase_hit F P (c := c) g hg_inj hv0 (hg_need v0 hv0)
      omega
    · right
      have hnotimg : f (Sum.inr j) ∉ S.image g := by
        intro h
        obtain ⟨w, hw, hw'⟩ := Finset.mem_image.1 h
        rw [hg w hw] at hw'
        exact absurd (hfb.1 hw') (by simp)
      have hF := card_filter_erase_miss F P (c := c) g hnotimg
      rw [if_pos (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
        by rw [hPu]; exact Finset.notMem_empty _⟩, hnotimg⟩)] at hA
      exact ⟨by omega, hgrp j⟩
  refine ⟨u, huS, upd c u g, fun v hv w hw => upd_of_ne (hne v hv) (hne w hw), ?_⟩
  refine ⟨upd_symm hI.symm u g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw w' hw' hvw hvw' heq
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
  · intro v hv w hw hvw
    rw [Finset.mem_insert] at hv hw
    rcases hv with rfl | hv
    · rw [hPu]; exact Finset.notMem_empty _
    · rcases hw with rfl | hw
      · rw [upd_right c g (hne v hv)]
        have := hg_need v hv
        unfold need at this
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 this).1).2
      · rw [upd_of_ne (hne v hv) (hne w hw)]; exact hI.avoid v hv w hw hvw
  · intro x hx; exact hI.uadj x (fun h => hx (Finset.mem_insert_of_mem h))
  · intro x hx; exact hI.empty x (fun h => hx (Finset.mem_insert_of_mem h))
  · intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · rw [hneedu, hPu, Finset.sdiff_empty, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, himg]
      omega
    · rw [hneedv v hv, Finset.card_erase_of_mem (hg_need v hv), hI.needcard v hv]; omega
  · intro γ
    rcases hcount γ with h | ⟨h, h2⟩
    · have := hI.bal γ; omega
    · omega
  · intro γ
    obtain ⟨r, hr⟩ := hI.par γ
    have hb := hI.bal γ
    rcases hcount γ with h | ⟨h, h2⟩
    · exact ⟨r, by omega⟩
    · exact ⟨r - 1, by omega⟩

/-- completion, even case -/
theorem completeE (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin q))
    (hV : Fintype.card V = q + 1) :
    ∀ k (S : Finset V) (c : V → V → Fin q), Sᶜ.card = k → InvE F P S c →
      ∃ c' : V → V → Fin q, (∀ v ∈ S, ∀ w ∈ S, c' v w = c v w) ∧ (∀ x y, c' x y = c' y x) ∧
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
    obtain ⟨u, hu, c1, hagree, hI1⟩ := place_oneE F P S c hV hI (by omega)
    have hk1 : (insert u S)ᶜ.card = k := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hu]
      rw [Finset.card_compl] at hk; omega
    obtain ⟨c', h1, h2, h3, h4⟩ := ih (insert u S) c1 hk1 hI1
    exact ⟨c', fun v hv w hw => (h1 v (mem_insert_of_mem hv) w (mem_insert_of_mem hw)).trans
      (hagree v hv w hw), h2, h3, h4⟩

end TwoClique
-- ===== E3Side =====

open Finset

namespace TwoClique

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Even side lemma: `|V| = q + 1` even, `q` colours, `|P v| + deg v = q`, every colour missing at an even
number of vertices, and `|V| ≥ 2·(touched)`. -/
theorem sideE (F : SimpleGraph V) [DecidableRel F.Adj] (P : V → Finset (Fin q))
    (hV : Fintype.card V = q + 1) (hev : Even (q + 1))
    (hA1 : ∀ v, (P v).card + F.degree v = q)
    (hA2 : ∀ γ, Even (univ.filter (fun v => γ ∈ P v)).card)
    (hD : 2 * (touched F).card ≤ q + 1) :
    ∃ c : V → V → Fin q, (∀ x y, c x y = c y x) ∧
      (∀ v a b, F.Adj v a → F.Adj v b → c v a = c v b → a = b) ∧
      ∀ v γ, ((∃ w, F.Adj v w ∧ c v w = γ) ↔ γ ∉ P v) := by
  classical
  set T := touched F with hT
  have hn : 0 < q := by obtain ⟨m, hm⟩ := hev; omega
  let K : SimpleGraph V :=
    { Adj := fun v w => v ∈ T ∧ w ∈ T ∧ F.Adj v w
      symm := ⟨fun v w h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun v h => F.irrefl h.2.2⟩ }
  have hKdeg : ∀ v ∈ T, K.degree v = (T.filter (fun w => F.Adj v w)).card := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [K, hv]
  have hTc : T.card + Tᶜ.card = q + 1 := by rw [Finset.card_add_card_compl, hV]
  have hPK : ∀ v ∈ T, (P v).card + K.degree v + 1 = T.card := by
    intro v hv
    have := hA1 v
    rw [degree_split F hv, ← hKdeg v hv, ← hT] at this
    omega
  obtain ⟨c, hcs, hcp, hca⟩ := greedy K P hn (fun v w h => by
    have := hPK v h.1; have := hPK w h.2.1; omega)
  have hempty : ∀ u ∉ T, P u = ∅ := by
    intro u hu
    have := hA1 u; have := degree_untouched F hu
    rw [← Finset.card_eq_zero]; omega
  have hI : InvE F P T c := by
    refine ⟨hcs, fun v hv w hw w' hw' h1 h2 h => hcp v w w' ⟨hv, hw, h1⟩ ⟨hv, hw', h2⟩ h,
      fun v hv w hw h => hca v w ⟨hv, hw, h⟩, fun u hu => adj_of_not_touched hu,
      hempty, fun v hv => ?_, fun γ => ?_, fun γ => ?_⟩
    · have hseen : (seen F T c v).card = K.degree v := by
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
    · have h1 : acnt F P T c γ ≤ (T.filter (fun v => γ ∉ P v)).card := by
        unfold acnt
        refine Finset.card_le_card fun v hv => ?_
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, fun h => ?_⟩
        have := hv.2; unfold need at this
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 this).1).2 h
      have := Finset.card_filter_le T (fun v => γ ∉ P v)
      omega
    · let M : SimpleGraph V :=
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
      have hX : (T.filter (fun v => γ ∈ P v)).card = (univ.filter (fun v => γ ∈ P v)).card := by
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          by_contra hv; rw [hempty v hv] at h; exact Finset.notMem_empty _ h
      have h2 := Finset.card_filter_add_card_filter_not (s := T) (fun v => γ ∈ P v)
      have hb : acnt F P T c γ ≤ Tᶜ.card := by
        have := Finset.card_filter_le T (fun v => γ ∉ P v); omega
      obtain ⟨w, hw⟩ := hWeven
      obtain ⟨x, hx⟩ := hA2 γ
      obtain ⟨m, hm⟩ := hev
      refine ⟨m - T.card + x + w, ?_⟩
      omega
  obtain ⟨c', -, h2, h3, h4⟩ := completeE F P hV _ T c rfl hI
  exact ⟨c', h2, h3, h4⟩

end TwoClique
-- ===== E4Pair =====

open Finset

namespace TwoClique

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- left degree -/
def dL (E : Finset (α × β)) (a : α) : ℕ := (E.filter (fun p => p.1 = a)).card
/-- right degree -/
def dR (E : Finset (α × β)) (b : β) : ℕ := (E.filter (fun p => p.2 = b)).card

/-- some edge is disjoint from `e` (at most `dL + dR - 1 < |E|` edges meet it) -/
lemma exists_disjoint {E : Finset (α × β)} {H : ℕ} (hE : E.card = 2 * H) {e : α × β} (he : e ∈ E)
    (h1 : dL E e.1 ≤ H) (h2 : dR E e.2 ≤ H) : ∃ f ∈ E, f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  by_contra hno
  push Not at hno
  have hsub : E ⊆ E.filter (fun p => p.1 = e.1) ∪ E.filter (fun p => p.2 = e.2) := by
    intro f hf
    by_cases h : f.1 = e.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hf, hno f hf h⟩)
  have hint : e ∈ E.filter (fun p => p.1 = e.1) ∩ E.filter (fun p => p.2 = e.2) := by
    simp [he]
  have := Finset.card_union_add_card_inter (E.filter (fun p => p.1 = e.1))
    (E.filter (fun p => p.2 = e.2))
  have := Finset.card_le_card hsub
  have := Finset.card_pos.2 ⟨e, hint⟩
  unfold dL at h1; unfold dR at h2
  omega

/-- two full left vertices carry all edges -/
lemma two_full_left {E : Finset (α × β)} {H : ℕ} (hE : E.card = 2 * H) {a1 a2 : α} (hne : a1 ≠ a2)
    (h1 : dL E a1 = H) (h2 : dL E a2 = H) : ∀ p ∈ E, p.1 = a1 ∨ p.1 = a2 := by
  have hd : Disjoint (E.filter (fun p => p.1 = a1)) (E.filter (fun p => p.1 = a2)) := by
    rw [Finset.disjoint_left]; intro p hp hp'
    rw [Finset.mem_filter] at hp hp'; exact hne (hp.2.symm.trans hp'.2)
  have hsub : E.filter (fun p => p.1 = a1) ∪ E.filter (fun p => p.1 = a2) ⊆ E := by
    intro p hp; rcases Finset.mem_union.1 hp with h | h <;> exact (Finset.mem_filter.1 h).1
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hd]; unfold dL at h1; unfold dL at h2; omega)
  intro p hp
  rw [← heq] at hp
  rcases Finset.mem_union.1 hp with h | h
  · exact Or.inl (Finset.mem_filter.1 h).2
  · exact Or.inr (Finset.mem_filter.1 h).2

lemma two_full_right {E : Finset (α × β)} {H : ℕ} (hE : E.card = 2 * H) {b1 b2 : β} (hne : b1 ≠ b2)
    (h1 : dR E b1 = H) (h2 : dR E b2 = H) : ∀ p ∈ E, p.2 = b1 ∨ p.2 = b2 := by
  have hd : Disjoint (E.filter (fun p => p.2 = b1)) (E.filter (fun p => p.2 = b2)) := by
    rw [Finset.disjoint_left]; intro p hp hp'
    rw [Finset.mem_filter] at hp hp'; exact hne (hp.2.symm.trans hp'.2)
  have hsub : E.filter (fun p => p.2 = b1) ∪ E.filter (fun p => p.2 = b2) ⊆ E := by
    intro p hp; rcases Finset.mem_union.1 hp with h | h <;> exact (Finset.mem_filter.1 h).1
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hd]; unfold dR at h1; unfold dR at h2; omega)
  intro p hp
  rw [← heq] at hp
  rcases Finset.mem_union.1 hp with h | h
  · exact Or.inl (Finset.mem_filter.1 h).2
  · exact Or.inr (Finset.mem_filter.1 h).2

/-- an edge at `a` avoiding the right vertex `b`, unless `a`'s only edge is `(a, b)` -/
lemma edge_at_left_avoiding {E : Finset (α × β)} {H : ℕ} (hpos : 0 < H) {a : α} (ha : dL E a = H)
    (b : β)
    (hH : H = 1 → (a, b) ∈ E → False) : ∃ f ∈ E, f.1 = a ∧ f.2 ≠ b := by
  by_contra hno
  push Not at hno
  have hsub : E.filter (fun p => p.1 = a) ⊆ {(a, b)} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_singleton]
    exact Prod.ext hp.2 (hno p hp.1 hp.2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  unfold dL at ha
  have hH1 : H = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (E.filter (fun p => p.1 = a)).card)
  have := hsub hp
  rw [Finset.mem_singleton] at this
  exact hH hH1 (this ▸ (Finset.mem_filter.1 hp).1)

end TwoClique
-- ===== E5Pair2 =====

open Finset

namespace TwoClique

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma edge_at_right_avoiding {E : Finset (α × β)} {H : ℕ} (hpos : 0 < H) {b : β} (hb : dR E b = H)
    (a : α) (hH : H = 1 → (a, b) ∈ E → False) : ∃ f ∈ E, f.2 = b ∧ f.1 ≠ a := by
  by_contra hno
  push Not at hno
  have hsub : E.filter (fun p => p.2 = b) ⊆ {(a, b)} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_singleton]
    exact Prod.ext (hno p hp.1 hp.2) hp.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  unfold dR at hb
  have hH1 : H = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (E.filter (fun p => p.2 = b)).card)
  have := hsub hp
  rw [Finset.mem_singleton] at this
  exact hH hH1 (this ▸ (Finset.mem_filter.1 hp).1)

omit [DecidableEq α] in
lemma two_le_dR {E : Finset (α × β)} {p p' : α × β} (hp : p ∈ E) (hp' : p' ∈ E) (h2 : p.2 = p'.2)
    (hne : p.1 ≠ p'.1) : 2 ≤ dR E p.2 := by
  unfold dR
  refine Finset.one_lt_card.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, p',
    Finset.mem_filter.2 ⟨hp', h2.symm⟩, fun h => hne (h ▸ rfl)⟩

omit [DecidableEq β] in
lemma two_le_dL {E : Finset (α × β)} {p p' : α × β} (hp : p ∈ E) (hp' : p' ∈ E) (h1 : p.1 = p'.1)
    (hne : p.2 ≠ p'.2) : 2 ≤ dL E p.1 := by
  unfold dL
  refine Finset.one_lt_card.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, p',
    Finset.mem_filter.2 ⟨hp', h1.symm⟩, fun h => hne (h ▸ rfl)⟩

omit [DecidableEq β] in
lemma exists_edge_at_left {E : Finset (α × β)} {H : ℕ} (hpos : 0 < H) {a : α} (ha : dL E a = H) :
    ∃ p ∈ E, p.1 = a := by
  unfold dL at ha
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (E.filter (fun p => p.1 = a)).card)
  exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩

omit [DecidableEq α] in
lemma exists_edge_at_right {E : Finset (α × β)} {H : ℕ} (hpos : 0 < H) {b : β} (hb : dR E b = H) :
    ∃ p ∈ E, p.2 = b := by
  unfold dR at hb
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (E.filter (fun p => p.2 = b)).card)
  exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩

/-- the step of the pairing lemma: two disjoint edges covering every full vertex -/
theorem exists_cover {E : Finset (α × β)} {H : ℕ} (hE : E.card = 2 * H) (hpos : 0 < H)
    (hdl : ∀ a, dL E a ≤ H) (hdr : ∀ b, dR E b ≤ H) :
    ∃ e ∈ E, ∃ f ∈ E, f.1 ≠ e.1 ∧ f.2 ≠ e.2 ∧ (∀ a, dL E a = H → a = e.1 ∨ a = f.1) ∧
      (∀ b, dR E b = H → b = e.2 ∨ b = f.2) := by
  -- at most two full vertices on each side
  have hL3 : ∀ a1 a2 a3, a1 ≠ a2 → dL E a1 = H → dL E a2 = H → dL E a3 = H → a3 = a1 ∨ a3 = a2 :=
    fun a1 a2 a3 hne h1 h2 h3 => by
      obtain ⟨p, hp, rfl⟩ := exists_edge_at_left hpos h3
      exact two_full_left hE hne h1 h2 p hp
  have hR3 : ∀ b1 b2 b3, b1 ≠ b2 → dR E b1 = H → dR E b2 = H → dR E b3 = H → b3 = b1 ∨ b3 = b2 :=
    fun b1 b2 b3 hne h1 h2 h3 => by
      obtain ⟨p, hp, rfl⟩ := exists_edge_at_right hpos h3
      exact two_full_right hE hne h1 h2 p hp
  by_cases hFF : ∃ e ∈ E, dL E e.1 = H ∧ dR E e.2 = H
  · obtain ⟨e, he, heL, heR⟩ := hFF
    -- an edge (a', e.2) with a' ≠ e.1 makes e.2 of degree ≥ 2
    have hblockR : ∀ a', a' ≠ e.1 → H = 1 → (a', e.2) ∈ E → False := fun a' hne hH h => by
      have := two_le_dR he h rfl (Ne.symm hne); have := hdr e.2; omega
    have hblockL : ∀ b', b' ≠ e.2 → H = 1 → (e.1, b') ∈ E → False := fun b' hne hH h => by
      have := two_le_dL he h rfl (Ne.symm hne); have := hdl e.1; omega
    by_cases hA : ∃ a', a' ≠ e.1 ∧ dL E a' = H
    · obtain ⟨a', ha'ne, ha'⟩ := hA
      obtain ⟨f, hf, hf1, hf2⟩ := edge_at_left_avoiding hpos ha' e.2 (hblockR a' ha'ne)
      refine ⟨e, he, f, hf, hf1 ▸ ha'ne, hf2, fun a ha => ?_, fun b hb => ?_⟩
      · rcases hL3 e.1 a' a (Ne.symm ha'ne) heL ha' ha with h | h
        · exact Or.inl h
        · exact Or.inr (h.trans hf1.symm)
      · by_cases hbe : b = e.2
        · exact Or.inl hbe
        · right
          -- two full rights e.2, b: every edge has right end e.2 or b
          rcases two_full_right hE (Ne.symm hbe) heR hb f hf with h | h
          · exact absurd h hf2
          · exact h.symm
    · push Not at hA
      by_cases hB : ∃ b', b' ≠ e.2 ∧ dR E b' = H
      · obtain ⟨b', hb'ne, hb'⟩ := hB
        obtain ⟨f, hf, hf2, hf1⟩ := edge_at_right_avoiding hpos hb' e.1 (hblockL b' hb'ne)
        refine ⟨e, he, f, hf, hf1, hf2 ▸ hb'ne, fun a ha => ?_, fun b hb => ?_⟩
        · left; by_contra h'; exact hA a h' ha
        · rcases hR3 e.2 b' b (Ne.symm hb'ne) heR hb' hb with h | h
          · exact Or.inl h
          · exact Or.inr (h.trans hf2.symm)
      · push Not at hB
        obtain ⟨f, hf, hf1, hf2⟩ := exists_disjoint hE he (hdl _) (hdr _)
        refine ⟨e, he, f, hf, hf1, hf2, fun a ha => ?_, fun b hb => ?_⟩
        · left; by_contra h'; exact hA a h' ha
        · left; by_contra h'; exact hB b h' hb
  · push Not at hFF
    by_cases hA : ∃ a0, dL E a0 = H
    · obtain ⟨a0, ha0⟩ := hA
      obtain ⟨e, he, rfl⟩ := exists_edge_at_left hpos ha0
      have heR : dR E e.2 ≠ H := hFF e he ha0
      -- no full right vertex is adjacent to a full left vertex
      by_cases hA' : ∃ a', a' ≠ e.1 ∧ dL E a' = H
      · obtain ⟨a', ha'ne, ha'⟩ := hA'
        have hblock : H = 1 → (a', e.2) ∈ E → False := fun hH h => by
          have := two_le_dR he h rfl (Ne.symm ha'ne); have := hdr e.2; omega
        obtain ⟨f, hf, hf1, hf2⟩ := edge_at_left_avoiding hpos ha' e.2 hblock
        refine ⟨e, he, f, hf, hf1 ▸ ha'ne, hf2, fun a ha => ?_, fun b hb => ?_⟩
        · rcases hL3 e.1 a' a (Ne.symm ha'ne) ha0 ha' ha with h | h
          · exact Or.inl h
          · exact Or.inr (h.trans hf1.symm)
        · exfalso
          obtain ⟨p, hp, rfl⟩ := exists_edge_at_right hpos hb
          rcases two_full_left hE (Ne.symm ha'ne) ha0 ha' p hp with h | h
          · exact hFF p hp (h ▸ ha0) hb
          · exact hFF p hp (h ▸ ha') hb
      · push Not at hA'
        by_cases hB : ∃ b', dR E b' = H
        · obtain ⟨b', hb'⟩ := hB
          have hb'ne : b' ≠ e.2 := fun h => heR (h ▸ hb')
          have hblock : H = 1 → (e.1, b') ∈ E → False := fun _ h => hFF (e.1, b') h ha0 hb'
          obtain ⟨f, hf, hf2, hf1⟩ := edge_at_right_avoiding hpos hb' e.1 hblock
          refine ⟨e, he, f, hf, hf1, hf2 ▸ hb'ne, fun a ha => ?_, fun b hb => ?_⟩
          · left; by_contra h'; exact hA' a h' ha
          · right
            by_contra h'
            rcases two_full_right hE (fun h => h' (hf2.trans h).symm) hb' hb e he with
              h | h
            · exact heR (h ▸ hb')
            · exact heR (h ▸ hb)
        · push Not at hB
          obtain ⟨f, hf, hf1, hf2⟩ := exists_disjoint hE he (hdl _) (hdr _)
          refine ⟨e, he, f, hf, hf1, hf2, fun a ha => ?_, fun b hb => absurd hb (hB b)⟩
          left; by_contra h'; exact hA' a h' ha
    · push Not at hA
      by_cases hB : ∃ b0, dR E b0 = H
      · obtain ⟨b0, hb0⟩ := hB
        obtain ⟨e, he, rfl⟩ := exists_edge_at_right hpos hb0
        by_cases hB' : ∃ b', b' ≠ e.2 ∧ dR E b' = H
        · obtain ⟨b', hb'ne, hb'⟩ := hB'
          have hblock : H = 1 → (e.1, b') ∈ E → False := fun hH h => by
            have := two_le_dL he h rfl (Ne.symm hb'ne); have := hdl e.1; omega
          obtain ⟨f, hf, hf2, hf1⟩ := edge_at_right_avoiding hpos hb' e.1 hblock
          refine ⟨e, he, f, hf, hf1, hf2 ▸ hb'ne, fun a ha => absurd ha (hA a), fun b hb => ?_⟩
          rcases hR3 e.2 b' b (Ne.symm hb'ne) hb0 hb' hb with h | h
          · exact Or.inl h
          · exact Or.inr (h.trans hf2.symm)
        · push Not at hB'
          obtain ⟨f, hf, hf1, hf2⟩ := exists_disjoint hE he (hdl _) (hdr _)
          refine ⟨e, he, f, hf, hf1, hf2, fun a ha => absurd ha (hA a), fun b hb => ?_⟩
          left; by_contra h'; exact hB' b h' hb
      · push Not at hB
        obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < E.card)
        obtain ⟨f, hf, hf1, hf2⟩ := exists_disjoint hE he (hdl _) (hdr _)
        exact ⟨e, he, f, hf, hf1, hf2, fun a ha => absurd ha (hA a), fun b hb => absurd hb (hB b)⟩

end TwoClique
-- ===== E6Pairing =====

open Finset

namespace TwoClique

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma dL_erase {E : Finset (α × β)} {x : α × β} (hx : x ∈ E) (a : α) :
    dL (E.erase x) a + (if x.1 = a then 1 else 0) = dL E a := by
  unfold dL
  have hfe : (E.erase x).filter (fun p => p.1 = a) = (E.filter (fun p => p.1 = a)).erase x :=
    Finset.filter_erase _ _ _
  rw [hfe]
  split_ifs with h
  · have hm : x ∈ E.filter (fun p => p.1 = a) := Finset.mem_filter.2 ⟨hx, h⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨x, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (s := E.filter (fun p => p.1 = a)) (a := x)
      (fun h' => h (Finset.mem_filter.1 h').2)]; simp

lemma dR_erase {E : Finset (α × β)} {x : α × β} (hx : x ∈ E) (b : β) :
    dR (E.erase x) b + (if x.2 = b then 1 else 0) = dR E b := by
  unfold dR
  have hfe : (E.erase x).filter (fun p => p.2 = b) = (E.filter (fun p => p.2 = b)).erase x :=
    Finset.filter_erase _ _ _
  rw [hfe]
  split_ifs with h
  · have hm : x ∈ E.filter (fun p => p.2 = b) := Finset.mem_filter.2 ⟨hx, h⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨x, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (s := E.filter (fun p => p.2 = b)) (a := x)
      (fun h' => h (Finset.mem_filter.1 h').2)]; simp

/-- Pairing lemma: a bipartite edge set with `2h` edges and all degrees `≤ h` splits into `h` pairs of
vertex-disjoint edges, labelled `0, …, h-1` by `π`. -/
theorem pairing : ∀ h (E : Finset (α × β)), E.card = 2 * h → (∀ a, dL E a ≤ h) →
    (∀ b, dR E b ≤ h) →
    ∃ π : α × β → ℕ, (∀ p ∈ E, π p < h) ∧ (∀ j < h, (E.filter (fun p => π p = j)).card = 2) ∧
      (∀ p ∈ E, ∀ p' ∈ E, p ≠ p' → π p = π p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2) := by
  intro h
  induction h with
  | zero =>
    intro E hE _ _
    rw [mul_zero, Finset.card_eq_zero] at hE
    subst hE
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ h ih =>
    intro E hE hdl hdr
    obtain ⟨e, he, f, hf, hf1, hf2, hcL, hcR⟩ := exists_cover hE (Nat.succ_pos h) hdl hdr
    have hfe : f ≠ e := fun h' => hf1 (h' ▸ rfl)
    have hf' : f ∈ E.erase e := Finset.mem_erase.2 ⟨hfe, hf⟩
    set E' := (E.erase e).erase f with hE'
    have hcard : E'.card = 2 * h := by
      rw [hE', Finset.card_erase_of_mem hf', Finset.card_erase_of_mem he, hE]; ring_nf; omega
    have hdl' : ∀ a, dL E' a ≤ h := by
      intro a
      have h1 := dL_erase he a; have h2 := dL_erase hf' a
      rw [← hE'] at h2
      have := hdl a
      by_cases ha : dL E a = h + 1
      · rcases hcL a ha with rfl | rfl
        · simp only [if_true] at h1; split_ifs at h2 <;> omega
        · simp only [if_true] at h2; split_ifs at h1 <;> omega
      · split_ifs at h1 h2 <;> omega
    have hdr' : ∀ b, dR E' b ≤ h := by
      intro b
      have h1 := dR_erase he b; have h2 := dR_erase hf' b
      rw [← hE'] at h2
      have := hdr b
      by_cases hb : dR E b = h + 1
      · rcases hcR b hb with rfl | rfl
        · simp only [if_true] at h1; split_ifs at h2 <;> omega
        · simp only [if_true] at h2; split_ifs at h1 <;> omega
      · split_ifs at h1 h2 <;> omega
    obtain ⟨π, hπ1, hπ2, hπ3⟩ := ih E' hcard hdl' hdr'
    have hmemE' : ∀ p ∈ E, p ≠ e → p ≠ f → p ∈ E' := fun p hp h1 h2 =>
      Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hp⟩⟩
    refine ⟨fun p => if p = e ∨ p = f then h else π p, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpe : p = e ∨ p = f
      · simp only [hpe, if_true]; omega
      · simp only [hpe, if_false]; push Not at hpe
        have := hπ1 p (hmemE' p hp hpe.1 hpe.2); omega
    · intro j hj
      by_cases hjh : j = h
      · subst hjh
        have : E.filter (fun p => (if p = e ∨ p = f then j else π p) = j) = {e, f} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpj⟩
            by_contra hno
            simp only [hno, if_false] at hpj
            push Not at hno
            have := hπ1 p (hmemE' p hp hno.1 hno.2); omega
          · intro hp
            rcases hp with rfl | rfl
            · exact ⟨he, by simp⟩
            · exact ⟨hf, by simp⟩
        rw [this, Finset.card_pair (Ne.symm hfe)]
      · have : E.filter (fun p => (if p = e ∨ p = f then h else π p) = j) =
            E'.filter (fun p => π p = j) := by
          ext p
          simp only [Finset.mem_filter, hE', Finset.mem_erase]
          constructor
          · rintro ⟨hp, hpj⟩
            have hno : ¬ (p = e ∨ p = f) := fun h' => by simp only [h', if_true] at hpj; omega
            simp only [hno, if_false] at hpj
            push Not at hno
            exact ⟨⟨hno.2, hno.1, hp⟩, hpj⟩
          · rintro ⟨⟨h1, h2, hp⟩, hpj⟩
            refine ⟨hp, ?_⟩
            have hno : ¬ (p = e ∨ p = f) := by push Not; exact ⟨h2, h1⟩
            simp only [hno, if_false]; exact hpj
        rw [this]; exact hπ2 j (by omega)
    · intro p hp p' hp' hne hpp
      by_cases h1 : p = e ∨ p = f <;> by_cases h2 : p' = e ∨ p' = f
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hf1.symm, hf2.symm⟩
        · exact ⟨hf1, hf2⟩
        · exact absurd rfl hne
      · simp only [h1, h2, if_true, if_false] at hpp
        push Not at h2
        have := hπ1 p' (hmemE' p' hp' h2.1 h2.2); omega
      · simp only [h1, h2, if_true, if_false] at hpp
        push Not at h1
        have := hπ1 p (hmemE' p hp h1.1 h1.2); omega
      · simp only [h1, h2, if_false] at hpp
        push Not at h1 h2
        exact hπ3 p (hmemE' p hp h1.1 h1.2) p' (hmemE' p' hp' h2.1 h2.2) hne hpp

end TwoClique
-- ===== E7Apply =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma cross_degE (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (hreg : G.IsRegularOfDegree q)
    {S : Finset W} (hS : S.card = q + 1) {x : W} (hx : x ∈ S) :
    (Sᶜ.filter (G.Adj x)).card = nd G S x := by
  have h1 := side_deg G hx
  have h2 := deg_split G S x
  rw [hreg x] at h2
  omega

lemma sum_cross_degE (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ}
    (hreg : G.IsRegularOfDegree q) {S : Finset W} (hS : S.card = q + 1) :
    ∑ x ∈ S, (Sᶜ.filter (G.Adj x)).card = NS G S := by
  unfold NS
  exact Finset.sum_congr rfl fun x hx => cross_degE G hreg hS hx

/-- Apply the even side lemma to one side `S` (|S| = q + 1 even, q colours). -/
theorem side_applyE (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (hev : Even (q + 1))
    (hreg : G.IsRegularOfDegree q) (S : Finset W) (hS : S.card = q + 1) (χ : W → W → Fin q)
    (hprop : ∀ x ∈ S, ∀ y ∉ S, ∀ y' ∉ S, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y')
    (hcls : ∀ γ, Even (S.filter (fun x => ∃ y ∉ S, G.Adj x y ∧ χ x y = γ)).card)
    (hN : 2 * NS G S ≤ q + 1) :
    ∃ cS : W → W → Fin q, (∀ x y, cS x y = cS y x) ∧
      (∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → cS x a = cS x b → a = b) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∉ S, G.Adj x z → cS x y ≠ χ x z) := by
  classical
  have hn : 0 < q := by obtain ⟨m, hm⟩ := hev; omega
  let V := {x // x ∈ S}
  have hV : Fintype.card V = q + 1 := by simp [V, hS]
  let F : SimpleGraph V :=
    { Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun x y h => h.symm⟩
      loopless := ⟨fun x h => G.irrefl h⟩ }
  let _ : DecidableRel F.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  let P : V → Finset (Fin q) := fun x => (Sᶜ.filter (G.Adj x.1)).image (χ x.1)
  have hFdeg : ∀ x : V, F.degree x = (S.filter (G.Adj x.1)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_subtype S (G.Adj x.1)]
    congr 1; ext y; simp [F]; exact fun _ => Finset.mem_attach _ _
  have hPcard : ∀ x : V, (P x).card = (Sᶜ.filter (G.Adj x.1)).card := by
    intro x
    refine Finset.card_image_of_injOn fun y hy y' hy' h => ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_compl] at hy hy'
    exact hprop x.1 x.2 y hy.1 y' hy'.1 hy.2 hy'.2 h
  have hA1 : ∀ x : V, (P x).card + F.degree x = q := by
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
  have hA2 : ∀ γ, Even (univ.filter (fun x : V => γ ∈ P x)).card := fun γ => by
    rw [hX]; exact hcls γ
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
  obtain ⟨c, hcs, hcp, hcc⟩ := sideE F P hV hev hA1 hA2 (by omega)
  let z : Fin q := ⟨0, hn⟩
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
-- ===== E8Main =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The even-split theorem (n = q + 1 even), as a pair colouring with q colours. -/
theorem two_clique_pairE (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (hev : Even (q + 1))
    (hreg : G.IsRegularOfDegree q) (hW : Fintype.card W = 2 * (q + 1)) (A : Finset W)
    (hA : A.card = q + 1)
    (hcut : 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ q + 1) :
    ∃ c : W → W → Fin q, (∀ x y, c x y = c y x) ∧
      ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z := by
  classical
  have hn : 0 < q := by obtain ⟨m, hm⟩ := hev; omega
  set B := Aᶜ with hBdef
  have hB : B.card = q + 1 := by rw [Finset.card_compl, hW, hA]; omega
  set E := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) with hEdef
  have hEA : E.card = NS G A := by rw [card_cross_eq, sum_cross_degE G hreg hA]
  have hEB : E.card = NS G B := by rw [card_cross_eq', sum_cross_degE G hreg hB]
  obtain ⟨h, hh⟩ := NS_even G A
  have hN : NS G A = 2 * h := by omega
  have hNB : NS G B = 2 * h := by omega
  have hmemE : ∀ a b, a ∈ A → b ∉ A → G.Adj a b → (a, b) ∈ E := fun a b ha hb hab => by
    simp [hEdef, ha, hBdef, hb, hab]
  -- degrees of the cross edge set
  have hdl : ∀ a, dL E a ≤ h := by
    intro a
    unfold dL
    by_cases ha : a ∈ A
    · have : (E.filter (fun p => p.1 = a)).card = (B.filter (G.Adj a)).card := by
        rw [← Finset.card_image_of_injective (B.filter (G.Adj a)) (Prod.mk_right_injective a)]
        refine congrArg Finset.card ?_; ext ⟨x, y⟩
        simp only [Finset.mem_filter, hEdef, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, rfl⟩; exact ⟨y, ⟨hy, hxy⟩, rfl⟩
        · rintro ⟨y', ⟨hy', hxy'⟩, he⟩
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          exact ⟨⟨⟨ha, hy'⟩, hxy'⟩, rfl⟩
      rw [this, cross_degE G hreg hA ha]
      have := nd_le_half G ha; omega
    · have : E.filter (fun p => p.1 = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpa
        rw [hEdef, Finset.mem_filter, Finset.mem_product] at hp
        exact ha (hpa ▸ hp.1.1)
      rw [this]; simp
  have hdr : ∀ b, dR E b ≤ h := by
    intro b
    unfold dR
    by_cases hb : b ∈ B
    · have : (E.filter (fun p => p.2 = b)).card = (Bᶜ.filter (G.Adj b)).card := by
        rw [← Finset.card_image_of_injective (Bᶜ.filter (G.Adj b)) (Prod.mk_left_injective b)]
        refine congrArg Finset.card ?_; ext ⟨x, y⟩
        simp only [Finset.mem_filter, hEdef, Finset.mem_product, Finset.mem_image, hBdef,
          compl_compl]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, rfl⟩; exact ⟨x, ⟨hx, hxy.symm⟩, rfl⟩
        · rintro ⟨x', ⟨hx', hxy'⟩, he⟩
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          exact ⟨⟨⟨hx', by simpa [hBdef] using hb⟩, hxy'.symm⟩, rfl⟩
      rw [this, cross_degE G hreg hB hb]
      have := nd_le_half G hb; omega
    · have : E.filter (fun p => p.2 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpb
        rw [hEdef, Finset.mem_filter, Finset.mem_product] at hp
        exact hb (hpb ▸ hp.1.2)
      rw [this]; simp
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := pairing h E (by omega) hdl hdr
  have hhq : h < q := by omega
  let col : W × W → Fin q := fun p => if hp : π p < q then ⟨π p, hp⟩ else ⟨0, hn⟩
  have hcol : ∀ p ∈ E, (col p).val = π p := fun p hp => by
    simp [col, show π p < q by have := hπ1 p hp; omega]
  let χ : W → W → Fin q := fun x y => if x ∈ A then col (x, y) else col (y, x)
  have hPA : ∀ x ∈ A, ∀ y ∉ A, ∀ y' ∉ A, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y' := by
    intro x hx y hy y' hy' hxy hxy' hc
    simp only [χ, hx, if_true] at hc
    have e1 := hmemE x y hx hy hxy; have e2 := hmemE x y' hx hy' hxy'
    have hb : π (x, y) = π (x, y') := by rw [← hcol _ e1, ← hcol _ e2, hc]
    by_contra hne
    exact (hπ3 _ e1 _ e2 (fun h => hne (congrArg Prod.snd h)) hb).1 rfl
  have hPB : ∀ x ∈ B, ∀ y ∉ B, ∀ y' ∉ B, G.Adj x y → G.Adj x y' → χ x y = χ x y' → y = y' := by
    intro x hx y hy y' hy' hxy hxy' hc
    have hxA : x ∉ A := Finset.mem_compl.1 hx
    have hyA : y ∈ A := by simpa [hBdef] using hy
    have hyA' : y' ∈ A := by simpa [hBdef] using hy'
    simp only [χ, hxA, if_false] at hc
    have e1 := hmemE y x hyA hxA hxy.symm; have e2 := hmemE y' x hyA' hxA hxy'.symm
    have hb : π (y, x) = π (y', x) := by rw [← hcol _ e1, ← hcol _ e2, hc]
    by_contra hne
    exact (hπ3 _ e1 _ e2 (fun h => hne (congrArg Prod.fst h)) hb).2 rfl
  have hfib : ∀ γ : Fin q, Even (E.filter (fun p => col p = γ)).card := by
    intro γ
    have : E.filter (fun p => col p = γ) = E.filter (fun p => π p = γ.val) :=
      Finset.filter_congr fun p hp => by rw [← hcol p hp]; exact Fin.val_inj.symm
    rw [this]
    by_cases hγ : γ.val < h
    · rw [hπ2 γ.val hγ]; exact even_two
    · have : E.filter (fun p => π p = γ.val) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp h'; have := hπ1 p hp; omega
      rw [this]; exact ⟨0, rfl⟩
  have hclsA : ∀ γ, Even (A.filter (fun x => ∃ y ∉ A, G.Adj x y ∧ χ x y = γ)).card := by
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
  have hclsB : ∀ γ, Even (B.filter (fun x => ∃ y ∉ B, G.Adj x y ∧ χ x y = γ)).card := by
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
  obtain ⟨cA, hAs, hAp, hAd⟩ := side_applyE G hev hreg A hA χ hPA hclsA (by omega)
  obtain ⟨cB, hBs, hBp, hBd⟩ := side_applyE G hev hreg B hB χ hPB hclsB (by omega)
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
-- ===== E9Final =====

namespace TwoClique

open SimpleGraph

/-- The even-split case of the threshold 1-factorization conjecture, n even: an (n - 1)-regular graph
on 2n vertices with a balanced cut A | Aᶜ crossed by at most n/2 edges is class 1. -/
theorem two_clique_even : ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ n →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1))) := by
  intro n hev hn4 G _ hreg A hA hcut
  have hq : n - 1 + 1 = n := by omega
  obtain ⟨c, hs, hc⟩ := two_clique_pairE G (q := n - 1) (by rw [hq]; exact hev) hreg
    (by rw [hq]; simp) A (by rw [hq]; exact hA) (by rw [hq]; exact hcut)
  exact coloring_of_pair' G c hs hc

end TwoClique

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R1.H1 := TwoClique.two_clique_even
