import OMAStatements.S_arxiv_2607_19412

/-!
Proof of Theorem 1 and Proposition 4 of arXiv 2607.19412 (Arnav Krishnan).

* Proposition 4: for `n ≥ 9` the outer vertices `u_0, …, u_7` force `u_8`; by rotation
  invariance of the closure they then force every outer vertex, and each `u_i` forces `v_i`.
* Lemma 2: in `P(12, 3)` the vertices `u_0, …, u_6` force `u_7`, and the same rotation argument
  applies, so `Z(P(12, 3)) ≤ 7`.
* Proposition 3 (`Z(P(12, 3)) ≥ 7`), which the source checks by computer, is proved here by a
  fort certificate: see the section on the lower bound.
-/
namespace OMA.ZeroForcingP123

open OMA.S_arxiv_2607_19412

section general

variable {V : Type*} (G : SimpleGraph V)

theorem forced_mono {S S' : Set V} (h : ∀ y ∈ S', Forced G S y) {x : V}
    (hx : Forced G S' x) : Forced G S x := by
  induction hx with
  | base hv => exact h _ hv
  | force _ hadj _ ihu ihrest => exact Forced.force ihu hadj ihrest

theorem forced_equiv (f : V ≃ V) (hf : ∀ a b, G.Adj (f a) (f b) ↔ G.Adj a b) {S : Set V}
    {x : V} (hx : Forced G S x) : Forced G (f '' S) (f x) := by
  induction hx with
  | base hv => exact Forced.base (Set.mem_image_of_mem f hv)
  | @force u w _ hadj _ ihu ihrest =>
    refine Forced.force ihu ((hf u w).2 hadj) ?_
    intro x' hx' hne
    have hx'' : x' = f (f.symm x') := (f.apply_symm_apply x').symm
    rw [hx''] at hx' hne ⊢
    exact ihrest _ ((hf _ _).1 hx') (fun h => hne (by rw [h]))

theorem zf_equiv (f : V ≃ V) (hf : ∀ a b, G.Adj (f a) (f b) ↔ G.Adj a b) {S : Set V}
    (hS : IsZeroForcingSet G S) : IsZeroForcingSet G (f '' S) := by
  intro y
  have := forced_equiv G f hf (hS (f.symm y))
  rwa [f.apply_symm_apply] at this

/-- If no vertex of `S` can force, nothing outside `S` is ever forced. -/
theorem forced_stuck {S : Set V}
    (h : ∀ u ∈ S, ∀ w, G.Adj u w → (∀ x, G.Adj u x → x ≠ w → x ∈ S) → w ∈ S) {v : V}
    (hv : Forced G S v) : v ∈ S := by
  induction hv with
  | base hv => exact hv
  | force _ hadj _ ihu ihrest => exact h _ ihu _ hadj ihrest

end general

section petersen

theorem adj_rot (n k : ℕ) (j : ZMod n) (a b : Bool × ZMod n) :
    (petersen n k).Adj (a.1, a.2 + j) (b.1, b.2 + j) ↔ (petersen n k).Adj a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [petersen, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, add_left_inj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) | (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩)
    · exact Or.inl (Or.inl ⟨x, y, by linear_combination z⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨x, y, by linear_combination z⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨x, y, by linear_combination z⟩))
    · exact Or.inr (Or.inl ⟨x, y, by linear_combination z⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, by linear_combination z⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, by linear_combination z⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) | (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩)
    · exact Or.inl (Or.inl ⟨x, y, by linear_combination z⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨x, y, by linear_combination z⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨x, y, by linear_combination z⟩))
    · exact Or.inr (Or.inl ⟨x, y, by linear_combination z⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, by linear_combination z⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, by linear_combination z⟩))

/-- Translation of all indices by `j`, an automorphism of `P(n, k)`. -/
def rot (n : ℕ) (j : ZMod n) : (Bool × ZMod n) ≃ (Bool × ZMod n) :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight j)

theorem rot_apply (n : ℕ) (j : ZMod n) (a : Bool × ZMod n) : rot n j a = (a.1, a.2 + j) := rfl

theorem rot_adj (n k : ℕ) (j : ZMod n) (a b : Bool × ZMod n) :
    (petersen n k).Adj (rot n j a) (rot n j b) ↔ (petersen n k).Adj a b := by
  rw [rot_apply, rot_apply]; exact adj_rot n k j a b

theorem outer_nbr {n k : ℕ} {i : ZMod n} {x : Bool × ZMod n}
    (h : (petersen n k).Adj (false, i) x) :
    x = (false, i + 1) ∨ x = (true, i) ∨ x = (false, i - 1) := by
  obtain ⟨x1, x2⟩ := x
  simp only [petersen, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq] at h
  obtain ⟨-, h⟩ := h
  rcases h with (⟨-, y, z⟩ | ⟨-, y, z⟩ | ⟨x, -, -⟩) | (⟨x, -, z⟩ | ⟨-, y, -⟩ | ⟨-, y, -⟩)
  · subst y z; exact Or.inl rfl
  · subst y z; exact Or.inr (Or.inl rfl)
  · exact absurd x (by simp)
  · subst x; right; right; simp only [Prod.mk.injEq, true_and]; rw [z]; ring
  · exact absurd y (by simp)
  · exact absurd y (by simp)

theorem inner_nbr {n k : ℕ} {i : ZMod n} {x : Bool × ZMod n}
    (h : (petersen n k).Adj (true, i) x) :
    x = (true, i + k) ∨ x = (false, i) ∨ x = (true, i - k) := by
  obtain ⟨x1, x2⟩ := x
  simp only [petersen, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq] at h
  obtain ⟨-, h⟩ := h
  rcases h with (⟨x, -, -⟩ | ⟨x, -, -⟩ | ⟨-, y, z⟩) | (⟨-, y, -⟩ | ⟨x, -, z⟩ | ⟨x, -, z⟩)
  · exact absurd x (by simp)
  · exact absurd x (by simp)
  · subst y z; exact Or.inl rfl
  · exact absurd y (by simp)
  · subst x z; exact Or.inr (Or.inl rfl)
  · subst x; right; right; simp only [Prod.mk.injEq, true_and]; rw [z]; ring

theorem adj_outer_succ (n k : ℕ) (hn : 2 ≤ n) (i : ZMod n) :
    (petersen n k).Adj (false, i) (false, i + 1) := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  simp only [petersen, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, true_and]
  refine ⟨fun h => h1 ?_, by simp⟩
  linear_combination -h

theorem adj_spoke (n k : ℕ) (i : ZMod n) : (petersen n k).Adj (false, i) (true, i) := by
  simp [petersen, SimpleGraph.fromRel_adj]

theorem adj_inner (n k : ℕ) (i : ZMod n) (hk : (k : ZMod n) ≠ 0) :
    (petersen n k).Adj (true, i) (true, i + k) := by
  simp only [petersen, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, true_and]
  refine ⟨fun h => hk ?_, by simp⟩
  linear_combination -h

/-- The first `m` outer vertices `u_0, …, u_(m-1)`. -/
def outerSet (n m : ℕ) : Finset (Bool × ZMod n) :=
  (Finset.range m).image fun i : ℕ => ((false, (i : ZMod n)) : Bool × ZMod n)

theorem mem_outerSet {n m : ℕ} {i : ℕ} (hi : i < m) :
    ((false, (i : ZMod n)) : Bool × ZMod n) ∈ (outerSet n m : Set (Bool × ZMod n)) := by
  simp only [outerSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨i, hi, rfl⟩

theorem card_outerSet {n m : ℕ} (hm : m ≤ n) : (outerSet n m).card = m := by
  unfold outerSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := (Prod.mk.injEq _ _ _ _ ▸ hij).2
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

/-- The rotation argument of the source (Proposition 4, Steps 2 and 3): if the first `m` outer
vertices force `u_m`, they force every vertex. -/
theorem outerSet_zf (n k m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hstep : Forced (petersen n k) (outerSet n m) (false, (m : ZMod n))) :
    IsZeroForcingSet (petersen n k) (outerSet n m) := by
  have : NeZero n := ⟨by omega⟩
  set G := petersen n k
  set S : Set (Bool × ZMod n) := (outerSet n m : Set (Bool × ZMod n))
  have hrot : ∀ x, Forced G S x → Forced G S (rot n 1 x) := by
    intro x hx
    have h1 := forced_equiv G (rot n 1) (rot_adj n k 1) hx
    refine forced_mono G ?_ h1
    rintro y ⟨z, hz, rfl⟩
    simp only [S, outerSet, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    rw [rot_apply]
    have : ((i : ZMod n) + 1) = ((i + 1 : ℕ) : ZMod n) := by push_cast; ring
    simp only
    rw [this]
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · exact Forced.base (mem_outerSet h)
    · have : i + 1 = m := by omega
      rw [this]; exact hstep
  have hout : ∀ i : ℕ, Forced G S (false, (i : ZMod n)) := by
    intro i
    induction i with
    | zero => exact Forced.base (mem_outerSet hm)
    | succ i ih =>
      have := hrot _ ih
      rw [rot_apply] at this
      simpa using this
  have hout' : ∀ z : ZMod n, Forced G S (false, z) := by
    intro z
    have := hout z.val
    rwa [ZMod.natCast_zmod_val] at this
  intro v
  obtain ⟨b, z⟩ := v
  cases b with
  | false => exact hout' z
  | true =>
    refine Forced.force (hout' z) (adj_spoke n k z) ?_
    intro x hx hne
    rcases outer_nbr hx with rfl | rfl | rfl
    · exact hout' _
    · exact absurd rfl hne
    · exact hout' _

end petersen

end OMA.ZeroForcingP123

namespace OMA.ZeroForcingP123

open OMA.S_arxiv_2607_19412

/-- Proposition 4, Step 1: in `P(n, 3)` with `n ≥ 9`, the first eight outer vertices force
`u_8` (via `u_1 → v_1`, `u_4 → v_4`, `v_4 → v_7`, `u_7 → u_8`). -/
theorem step_eight (n : ℕ) (hn : 9 ≤ n) :
    Forced (petersen n 3) (outerSet n 8) (false, ((8 : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  set G := petersen n 3
  set S : Set (Bool × ZMod n) := (outerSet n 8 : Set (Bool × ZMod n))
  have hb : ∀ i : ℕ, i < 8 → Forced G S (false, (i : ZMod n)) :=
    fun i hi => Forced.base (mem_outerSet hi)
  have h3 : ((3 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  -- u_i forces v_i for 1 ≤ i ≤ 6
  have hv : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → Forced G S (true, (i : ZMod n)) := by
    intro i h1 h2
    refine Forced.force (hb i (by omega)) (adj_spoke n 3 _) ?_
    intro x hx hne
    rcases outer_nbr hx with rfl | rfl | rfl
    · have := hb (i + 1) (by omega); push_cast at this; exact this
    · exact absurd rfl hne
    · have := hb (i - 1) (by omega)
      rw [Nat.cast_sub h1, Nat.cast_one] at this; exact this
  have hv7 : Forced G S (true, ((7 : ℕ) : ZMod n)) := by
    have e : ((4 : ℕ) : ZMod n) + ((3 : ℕ) : ZMod n) = ((7 : ℕ) : ZMod n) := by push_cast; ring
    rw [← e]
    refine Forced.force (hv 4 (by norm_num) (by norm_num)) (adj_inner n 3 _ h3) ?_
    intro x hx hne
    rcases inner_nbr hx with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hb 4 (by norm_num)
    · have e2 : ((4 : ℕ) : ZMod n) - ((3 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [e2]; exact hv 1 le_rfl (by norm_num)
  have e : ((7 : ℕ) : ZMod n) + 1 = ((8 : ℕ) : ZMod n) := by push_cast; ring
  rw [← e]
  refine Forced.force (hb 7 (by norm_num)) (adj_outer_succ n 3 (by omega) _) ?_
  intro x hx hne
  rcases outer_nbr hx with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact hv7
  · have e2 : ((7 : ℕ) : ZMod n) - 1 = ((6 : ℕ) : ZMod n) := by push_cast; ring
    rw [e2]; exact hb 6 (by norm_num)

/-- Proposition 4 of the source. -/
theorem upper_eight (n : ℕ) (hn : 9 ≤ n) : zeroForcingNumber (petersen n 3) ≤ 8 := by
  apply Nat.sInf_le
  exact ⟨outerSet n 8, card_outerSet (by omega),
    outerSet_zf n 3 8 (by omega) (by norm_num) (step_eight n hn)⟩

/-- Lemma 2 of the source: in `P(12, 3)` the first seven outer vertices force `u_7` (via
`u_1 → v_1`, `u_4 → v_4`, `v_1 → v_10`, `v_4 → v_7`, `v_7 → u_7`), hence everything. -/
theorem step_seven :
    Forced (petersen 12 3) (outerSet 12 7) (false, ((7 : ℕ) : ZMod 12)) := by
  set G := petersen 12 3
  set S : Set (Bool × ZMod 12) := (outerSet 12 7 : Set (Bool × ZMod 12))
  have hb : ∀ i : ℕ, i < 7 → Forced G S (false, (i : ZMod 12)) :=
    fun i hi => Forced.base (mem_outerSet hi)
  have hv : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → Forced G S (true, (i : ZMod 12)) := by
    intro i h1 h2
    refine Forced.force (hb i (by omega)) (adj_spoke 12 3 _) ?_
    intro x hx hne
    rcases outer_nbr hx with rfl | rfl | rfl
    · have := hb (i + 1) (by omega); push_cast at this; exact this
    · exact absurd rfl hne
    · have := hb (i - 1) (by omega)
      rw [Nat.cast_sub h1, Nat.cast_one] at this; exact this
  have h3 : ((3 : ℕ) : ZMod 12) ≠ 0 := by decide
  have hv10 : Forced G S (true, (10 : ZMod 12)) := by
    have hadj : G.Adj (true, ((1 : ℕ) : ZMod 12)) (true, (10 : ZMod 12)) := by
      have := (adj_inner 12 3 (10 : ZMod 12) h3).symm
      have e : (10 : ZMod 12) + ((3 : ℕ) : ZMod 12) = ((1 : ℕ) : ZMod 12) := by decide
      rwa [e] at this
    refine Forced.force (hv 1 le_rfl (by norm_num)) hadj ?_
    intro x hx hne
    rcases inner_nbr hx with rfl | rfl | rfl
    · have e : ((1 : ℕ) : ZMod 12) + ((3 : ℕ) : ZMod 12) = ((4 : ℕ) : ZMod 12) := by decide
      rw [e]; exact hv 4 (by norm_num) (by norm_num)
    · exact hb 1 (by norm_num)
    · exact absurd (by decide) hne
  have hv7 : Forced G S (true, (7 : ZMod 12)) := by
    have hadj : G.Adj (true, ((4 : ℕ) : ZMod 12)) (true, (7 : ZMod 12)) := by
      have := adj_inner 12 3 ((4 : ℕ) : ZMod 12) h3
      have e : ((4 : ℕ) : ZMod 12) + ((3 : ℕ) : ZMod 12) = 7 := by decide
      rwa [e] at this
    refine Forced.force (hv 4 (by norm_num) (by norm_num)) hadj ?_
    intro x hx hne
    rcases inner_nbr hx with rfl | rfl | rfl
    · exact absurd (by decide) hne
    · exact hb 4 (by norm_num)
    · have e : ((4 : ℕ) : ZMod 12) - ((3 : ℕ) : ZMod 12) = ((1 : ℕ) : ZMod 12) := by decide
      rw [e]; exact hv 1 le_rfl (by norm_num)
  have hadj : G.Adj (true, (7 : ZMod 12)) (false, ((7 : ℕ) : ZMod 12)) :=
    (adj_spoke 12 3 _).symm
  refine Forced.force hv7 hadj ?_
  intro x hx hne
  rcases inner_nbr hx with rfl | rfl | rfl
  · have e : (7 : ZMod 12) + ((3 : ℕ) : ZMod 12) = 10 := by decide
    rw [e]; exact hv10
  · exact absurd (by decide) hne
  · have e : (7 : ZMod 12) - ((3 : ℕ) : ZMod 12) = ((4 : ℕ) : ZMod 12) := by decide
    rw [e]; exact hv 4 (by norm_num) (by norm_num)

theorem upper_seven : zeroForcingNumber (petersen 12 3) ≤ 7 := by
  apply Nat.sInf_le
  exact ⟨outerSet 12 7, card_outerSet (by norm_num),
    outerSet_zf 12 3 7 (by norm_num) (by norm_num) step_seven⟩

end OMA.ZeroForcingP123

namespace OMA.ZeroForcingP123

open OMA.S_arxiv_2607_19412

/-! ### The lower bound `Z(P(12, 3)) ≥ 7`

Vertices are coded by `0, …, 23` (`u_i ↦ i`, `v_i ↦ 12 + i`) and vertex sets by bit masks. A
fort is a nonempty vertex set `F` such that no vertex outside `F` has exactly one neighbour in
`F`; a zero forcing set meets every fort. A zero forcing set `S` with `|S| ≤ 6` has a first
force `u → w`; after a rotation `u` has index `0`, so `S` contains one of six explicit triples
(`u` and its two neighbours other than `w`). The remaining at most three vertices of `S` would
have to meet every fort of the explicit list `forts` that avoids that triple, and a
kernel-checked hitting-set search shows that no three vertices do. The forts were found as the
complements of the closures of the candidate sets. -/

def enc (v : Bool × ZMod 12) : ℕ := (if v.1 then 12 else 0) + v.2.val

def dec (c : ℕ) : Bool × ZMod 12 := (decide (12 ≤ c), ((c % 12 : ℕ) : ZMod 12))

def nbrs (u : ℕ) : List ℕ :=
  if u < 12 then [(u + 1) % 12, (u + 11) % 12, u + 12]
  else [12 + (u + 3) % 12, 12 + (u + 9) % 12, u - 12]

def verts : List ℕ := List.range 24

instance : DecidableRel (petersen 12 3).Adj := fun a b =>
  decidable_of_iff' _ (SimpleGraph.fromRel_adj _ a b)

theorem adj_iff : ∀ a b : Bool × ZMod 12, (petersen 12 3).Adj a b ↔ enc b ∈ nbrs (enc a) := by
  decide

theorem enc_dec : ∀ c < 24, enc (dec c) = c := by decide

theorem enc_lt : ∀ v : Bool × ZMod 12, enc v < 24 := by decide

theorem nbrs_lt : ∀ a : Bool × ZMod 12, ∀ c ∈ nbrs (enc a), c < 24 := by decide

theorem enc_inj {a b : Bool × ZMod 12} (h : enc a = enc b) : a = b := by
  revert a b; decide

/-- `F` (a bit mask) is a fort: every vertex outside `F` with a neighbour in `F` has a second
one. -/
def isFortB (F : ℕ) : Bool :=
  verts.all fun x => F.testBit x || (nbrs x).all fun w =>
    !F.testBit w || (nbrs x).any fun c => c != w && F.testBit c

/-- `cover k L`: some set of at most `k` vertices meets every mask of `L`. -/
def cover : ℕ → List ℕ → Bool
  | 0, L => L.isEmpty
  | _ + 1, [] => true
  | k + 1, F :: rest => verts.any fun x => F.testBit x && cover k (rest.filter fun G => !G.testBit x)

theorem cover_complete : ∀ (k : ℕ) (L : List ℕ) (T : Finset ℕ), (∀ x ∈ T, x < 24) →
    (∀ F ∈ L, ∃ x ∈ T, F.testBit x = true) → T.card ≤ k → cover k L = true := by
  intro k
  induction k with
  | zero =>
    intro L T _ hL hk
    cases L with
    | nil => rfl
    | cons F rest =>
      obtain ⟨x, hx, -⟩ := hL F (by simp)
      have := Finset.card_pos.2 ⟨x, hx⟩
      omega
  | succ k ih =>
    intro L T hT hL hk
    cases L with
    | nil => rfl
    | cons F rest =>
      obtain ⟨x, hx, hFx⟩ := hL F (by simp)
      simp only [cover, List.any_eq_true, Bool.and_eq_true]
      refine ⟨x, by simp [verts, hT x hx], hFx, ?_⟩
      apply ih _ (T.erase x)
      · intro y hy; exact hT y (Finset.mem_of_mem_erase hy)
      · intro G hG
        simp only [List.mem_filter, Bool.not_eq_true'] at hG
        obtain ⟨z, hz, hGz⟩ := hL G (by simp [hG.1])
        refine ⟨z, Finset.mem_erase.2 ⟨?_, hz⟩, hGz⟩
        rintro rfl; rw [hG.2] at hGz; exact Bool.false_ne_true hGz
      · rw [Finset.card_erase_of_mem hx]; omega

theorem fort_avoid {F : ℕ} (hF : isFortB F = true) {S : Set (Bool × ZMod 12)}
    (hS : ∀ v ∈ S, F.testBit (enc v) = false) {y : Bool × ZMod 12}
    (hy : Forced (petersen 12 3) S y) : F.testBit (enc y) = false := by
  induction hy with
  | base hv => exact hS _ hv
  | @force u w _ hadj _ ihu ihrest =>
    by_contra hw
    rw [Bool.not_eq_false] at hw
    simp only [isFortB, verts, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hF
    rcases hF (enc u) (enc_lt u) with h | h
    · rw [ihu] at h; exact Bool.false_ne_true h
    · rcases h (enc w) ((adj_iff u w).1 hadj) with h' | ⟨c, hc, hcw, hFc⟩
      · rw [hw] at h'; exact absurd h' (by simp)
      · have hdc : enc (dec c) = c := enc_dec c (nbrs_lt u c hc)
        have hadj' : (petersen 12 3).Adj u (dec c) := (adj_iff u (dec c)).2 (by rw [hdc]; exact hc)
        have hne : dec c ≠ w := by rintro rfl; exact hcw hdc.symm
        have := ihrest (dec c) hadj' hne
        rw [hdc, hFc] at this
        exact absurd this (by simp)

def forts : List ℕ := [
  1794228, 3588456, 7176912, 12806166, 14183682, 14353824, 14378260, 14379170,
  5991702, 5991842, 10186006, 10186146, 13329844, 13331874, 13854132, 13856162,
  14247348, 14248118, 14312884, 14313654, 14362806, 14363926, 14370998, 14372118,
  3121660, 4943286, 5186556, 5467574, 5860790, 5926326, 5975478, 5983670,
  6243320, 9137590, 9661878, 10055094, 10120630, 10169782, 10177974, 10373112,
  12486640, 13200822, 13266358, 13315510, 13323702, 13725110, 13790646, 13839798,
  13847990, 14233014, 14241206, 14298550, 14306742, 4055548, 4186588, 5727228,
  6120444, 6185980, 6251388, 6251484, 6251500, 6792188, 7054332, 7250940,
  7316348, 7316412, 7316460, 8111096, 8373176, 11454456, 12240888, 12371960,
  12502776, 12502968, 12503000, 13584376, 14108664, 14501880, 14632696, 14632824,
  14632920, 16222192, 16746352, 5074686, 6107130, 7595004, 7726076, 7856892,
  7857084, 7857116, 7857140, 7988220, 8053756, 8119164, 8119260, 8119276,
  8184828, 8250236, 8250300, 8250348, 8315644, 8315836, 8315868, 8315892,
  8381052, 8381164, 8381244, 8381276, 8381300, 8381340, 8381356, 8381388,
  8381412, 9398268, 9858942, 9915390, 9922556, 10315772, 10430460, 10446716,
  10446812, 10446828, 13068284, 13447134, 13461500, 13527036, 13592316, 13592444,
  13592540, 13592556, 13985788, 14045166, 14051324, 14100476, 14116604, 14116732,
  14116828, 14116844, 14444540, 14493692, 14509820, 14509948, 14510044, 14510060,
  14559228, 14575356, 14575484, 14575580, 14575596, 14624508, 14624636, 14624732,
  14640764, 14640860, 14640876, 14641004, 14641100, 15190008, 15452152, 15713784,
  15714168, 15714232, 15714280, 15721596, 15976440, 16107512, 16238328, 16238520,
  16238552, 16246332, 16369656, 16500472, 16500600, 16500696, 16631288, 16631672,
  16631736, 16631784, 16639884, 16705476, 16762104, 16762328, 16762488, 16762552,
  16762600, 16762680, 16762712, 16762776, 16762824, 1011710, 1535998, 1929214,
  1994750, 2043902, 2052094, 2060158, 2060254, 2060270, 2060282, 4681726,
  5140478, 5197822, 5205886, 5205982, 5205998, 5206010, 5599230, 5664766,
  5713918, 5722110, 5730046, 5730174, 5730270, 5730286, 5730298, 6057982,
  6115326, 6123390, 6123486, 6123502, 6172670, 6180862, 6188798, 6188926,
  6189022, 6189038, 6189050, 6230014, 6237950, 6238078, 6238174, 6238190,
  6246142, 6246270, 6246366, 6246382, 6254206, 6254302, 6254318, 6254330,
  6254446, 6254458, 6254542, 6254554, 8876030, 9269246, 9334782, 9383934,
  9392126, 9399294, 9400062, 9400190, 9400286, 9400302, 9400314, 9793534,
  9908222, 9924350, 9924574, 9924590, 9924602, 10252286, 10301438, 10309630,
  10316798, 10317566, 10317694, 10317790, 10317806, 10317818, 10366974, 10382334,
  10383102, 10383326, 10383342, 10424318, 10431486, 10432254, 10432382, 10432478,
  10432494, 10432506, 10440446, 10440574, 10440670, 10440686, 10447742, 10447838,
  10447854, 10447866, 10448510, 10448606, 10448622, 10448634, 10448750, 10448762,
  10448846, 10448858, 11003900, 11266044, 11397116, 11527932, 11528060, 11528124,
  11528156, 11528172, 11528180, 11790332, 11921404, 12036092, 12052220, 12052412,
  12052444, 12052468, 12183548, 12298236, 12314492, 12314588, 12314604, 12429308,
  12445436, 12445564, 12445628, 12445660, 12445676, 12445684, 12560124, 12560252,
  12560316, 12560348, 12560364, 12576380, 12576476, 12576492, 12576572, 12576604,
  12576628, 12576668, 12576684, 12576716, 12576724, 12576740, 12939262, 13004798,
  13053950, 13062142, 13070318, 13070330, 13398014, 13455358, 13462526, 13463422,
  13463534, 13463546, 13512702, 13520894, 13528062, 13528830, 13528958, 13529054,
  13529070, 13529082, 13570046, 13577982, 13578110, 13578222, 13578234, 13585406,
  13586174, 13586302, 13586398, 13586414, 13593582, 13593594, 13594350, 13594362,
  13594478, 13594490, 13594574, 13594586, 13922302, 13971454, 13979646, 13986814,
  13987582, 13987710, 13987806, 13987822, 13987834, 14036990, 14052350, 14053118,
  14053342, 14053370, 14094334, 14101502, 14102270, 14102398, 14102494, 14102510,
  14102522, 14110462, 14110590, 14110686, 14117870, 14117882, 14118638, 14118650,
  14118766, 14118778, 14118862, 14118874, 14430206, 14438398, 14445566, 14446334,
  14487550, 14494718, 14495486, 14495614, 14495726, 14502910, 14503678, 14503806,
  14503902, 14503918, 14510974, 14511070, 14511086, 14511098, 14511742, 14511838,
  14511854, 14511866, 14553086, 14560254, 14561022, 14561150, 14561246, 14561262,
  14561274, 14568446, 14569214, 14569342, 14569438, 14576510, 14576606, 14576622,
  14576634, 14577278, 14577374, 14577390, 14577402, 14617598, 14618366, 14618494,
  14618590, 14625662, 14625758, 14625774, 14625786, 14626430, 14626526, 14626542,
  14626554, 14626670, 14626682, 14626766, 14626778, 14633854, 14633950, 14633966,
  14634622, 14634718, 14634734, 14634862, 14634958, 14642030, 14642042, 14642126,
  14642138, 14642798, 14642810, 14642894, 14642906, 14936060, 15067132, 15132668,
  15197692, 15197948, 15198076, 15198140, 15198172, 15198188, 15198196, 15329276,
  15394812, 15460092, 15460220, 15460316, 15460332, 15525884, 15590908, 15591292,
  15591356, 15591404, 15656444, 15656700, 15656828, 15656892, 15656924, 15656940,
  15656948, 15721948, 15721964, 15722172, 15722220, 15722300, 15722332, 15722348,
  15722356, 15722396, 15722412, 15722444, 15722468, 15853564, 15919100, 15968252,
  15984380, 15984508, 15984604, 15984620, 16050172, 16099324, 16115196, 16115452,
  16115580, 16115644, 16115676, 16115692, 16115700, 16164860, 16180988, 16181180,
  16181212, 16181236, 16229884, 16230140, 16230268, 16230332, 16230364, 16230380,
  16246012, 16246236, 16246492, 16246508, 16246516, 16246620, 16246644, 16246684,
  16246700, 16246732, 16246740, 16246756, 16312316, 16361468, 16377596, 16377724,
  16377820, 16377836, 16427004, 16443132, 16443260, 16443356, 16443372, 16492284,
  16492412, 16492508, 16508540, 16508636, 16508652, 16508780, 16508876, 16558076,
  16573948, 16574204, 16574332, 16574396, 16574428, 16574444, 16574452, 16623100,
  16623484, 16623548, 16623596, 16639228, 16639356, 16639452, 16639468, 16639612,
  16639676, 16639724, 16639804, 16639836, 16639852, 16639860, 16639972, 16688636,
  16688892, 16689020, 16689084, 16689116, 16689132, 16704764, 16704988, 16705148,
  16705212, 16705244, 16705260, 16705268, 16705340, 16705372, 16705396, 16705436,
  16705452, 16753916, 16754044, 16754140, 16754300, 16754364, 16754412, 16754492,
  16754524, 16754540, 16754588, 16754636, 16770268, 16770284, 16770508, 16770652,
  16770668, 16770676, 16770716, 16770732, 16770764, 16770788, 16770860, 16770892,
  16770916]

def cases : List (List ℕ) :=
  [[0, 11, 12], [0, 1, 12], [0, 1, 11], [12, 21, 0], [12, 15, 0], [12, 15, 21]]

theorem forts_ok : forts.all isFortB = true := by decide +kernel

theorem forts_nonempty : forts.all (fun F => verts.any F.testBit) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cases_cover :
    cases.all (fun p => !cover 3 (forts.filter fun F => p.all fun c => !F.testBit c)) = true := by
  decide +kernel

theorem cases_card : ∀ p ∈ cases, p.toFinset.card = 3 := by decide

theorem cases_hit : ∀ a : Bool × ZMod 12, a.2 = 0 → ∀ w ∈ nbrs (enc a),
    ∃ p ∈ cases, ∀ c ∈ p, c = enc a ∨ (c ∈ nbrs (enc a) ∧ c ≠ w) := by
  decide

end OMA.ZeroForcingP123

namespace OMA.ZeroForcingP123

open OMA.S_arxiv_2607_19412

theorem lower_seven (S : Finset (Bool × ZMod 12))
    (hS : IsZeroForcingSet (petersen 12 3) (S : Set (Bool × ZMod 12))) : 7 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  set G := petersen 12 3
  -- some vertex lies outside `S`
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Bool × ZMod 12)) ⊆ S := fun x _ => h x
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    have h24 : Fintype.card (Bool × ZMod 12) = 24 := by rfl
    omega
  -- a first force `u → w` from `S`
  obtain ⟨u, hu, w, hadj, hrest, hw⟩ : ∃ u ∈ (S : Set (Bool × ZMod 12)), ∃ w, G.Adj u w ∧
      (∀ x, G.Adj u x → x ≠ w → x ∈ (S : Set (Bool × ZMod 12))) ∧
      w ∉ (S : Set (Bool × ZMod 12)) := by
    by_contra h
    push Not at h
    exact hv (forced_stuck G h (hS v))
  -- rotate so that `u` has index `0`
  set f := rot 12 (-u.2)
  have hfa := rot_adj 12 3 (-u.2)
  set S' : Finset (Bool × ZMod 12) := S.map f.toEmbedding
  have hS'c : (S' : Set (Bool × ZMod 12)) = f '' (S : Set (Bool × ZMod 12)) := by
    simp [S', Finset.coe_map]
  have hS' : IsZeroForcingSet G (S' : Set (Bool × ZMod 12)) := by
    rw [hS'c]; exact zf_equiv G f hfa hS
  have hcard : S'.card = S.card := Finset.card_map _
  have memS' : ∀ y, y ∈ S' ↔ f.symm y ∈ S := by
    intro y; simp only [S', Finset.mem_map_equiv]
  have hu' : f u ∈ S' := by rw [memS', Equiv.symm_apply_apply]; exact hu
  have hw' : f w ∉ S' := by rw [memS', Equiv.symm_apply_apply]; exact hw
  have hadj' : G.Adj (f u) (f w) := (hfa u w).2 hadj
  have hrest' : ∀ x, G.Adj (f u) x → x ≠ f w → x ∈ S' := by
    intro x hx hne
    rw [memS']
    have hx' : x = f (f.symm x) := (f.apply_symm_apply x).symm
    rw [hx'] at hx hne
    exact hrest _ ((hfa _ _).1 hx) (fun h => hne (by rw [h]))
  have hu0 : (f u).2 = 0 := by rw [rot_apply]; simp
  -- the coded set
  set R : Finset ℕ := S'.image enc
  have hR : ∀ x ∈ R, x < 24 := by
    intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact enc_lt y
  have hRc : R.card ≤ 6 := (Finset.card_image_le).trans (by omega)
  obtain ⟨p, hp, hpc⟩ := cases_hit (f u) hu0 (enc (f w)) ((adj_iff _ _).1 hadj')
  have hpR : p.toFinset ⊆ R := by
    intro c hc
    rw [List.mem_toFinset] at hc
    rcases hpc c hc with rfl | ⟨hcn, hcw⟩
    · exact Finset.mem_image_of_mem _ hu'
    · have hdc : enc (dec c) = c := enc_dec c (nbrs_lt _ c hcn)
      have hy : G.Adj (f u) (dec c) := (adj_iff _ _).2 (by rw [hdc]; exact hcn)
      have hne : dec c ≠ f w := by rintro h; rw [h] at hdc; exact hcw hdc.symm
      rw [← hdc]
      exact Finset.mem_image_of_mem _ (hrest' _ hy hne)
  set T := R \ p.toFinset
  have hTc : T.card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hpR, cases_card p hp]; omega
  have hcov := cover_complete 3 (forts.filter fun F => p.all fun c => !F.testBit c) T
    (fun x hx => hR x (Finset.mem_sdiff.1 hx).1) ?_ hTc
  · have h := cases_cover
    rw [List.all_eq_true] at h
    have := h p hp
    rw [hcov] at this
    exact absurd this (by simp)
  · intro F hF
    rw [List.mem_filter, List.all_eq_true] at hF
    obtain ⟨hFf, hFp⟩ := hF
    have hFort : isFortB F = true := List.all_eq_true.1 forts_ok F hFf
    have hne := List.all_eq_true.1 forts_nonempty F hFf
    rw [List.any_eq_true] at hne
    obtain ⟨c, hc, hFc⟩ := hne
    simp only [verts, List.mem_range] at hc
    by_contra hmiss
    push Not at hmiss
    have hav : ∀ v ∈ (S' : Set (Bool × ZMod 12)), F.testBit (enc v) = false := by
      intro v hv
      by_contra hb
      rw [Bool.not_eq_false] at hb
      have hvR : enc v ∈ R := Finset.mem_image_of_mem _ hv
      by_cases hvp : enc v ∈ p
      · have := hFp (enc v) hvp
        rw [hb] at this; exact absurd this (by simp)
      · have := hmiss (enc v) (Finset.mem_sdiff.2 ⟨hvR, by rwa [List.mem_toFinset]⟩)
        rw [hb] at this; exact absurd this (by simp)
    have := fort_avoid hFort hav (hS' (dec c))
    rw [enc_dec c hc, hFc] at this
    exact absurd this (by simp)

theorem eq_seven : zeroForcingNumber (petersen 12 3) = 7 := by
  apply le_antisymm upper_seven
  refine le_csInf ⟨7, outerSet 12 7, card_outerSet (by norm_num),
    outerSet_zf 12 3 7 (by norm_num) (by norm_num) step_seven⟩ ?_
  rintro k ⟨S, rfl, hS⟩
  exact lower_seven S hS

end OMA.ZeroForcingP123

open OMA.ZeroForcingP123 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19412.main :=
  ⟨eq_seven, upper_eight⟩
