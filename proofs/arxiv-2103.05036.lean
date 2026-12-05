import OMAStatements.S_arxiv_2103_05036

namespace RotBound
open Equiv Equiv.Perm Finset Classical
variable {A B : Type*} [Fintype A] [Fintype B]
variable (p : Perm A) (i : B ↪ A)

-- A leg follows the ambient permutation between consecutive visits to the embedded set.
def Leg (x y : B) (k : ℕ) : Prop :=
  0 < k ∧ (p ^ k) (i x) = i y ∧ ∀ j, 0 < j → j < k → (p ^ j) (i x) ∉ Set.range i

lemma leg_exists (x : B) : ∃ k y, Leg p i x y k := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ (p ^ k) (i x) ∈ Set.range i :=
    ⟨orderOf p, orderOf_pos p, by simp⟩
  obtain ⟨hk, y, hy⟩ := Nat.find_spec h
  exact ⟨_, y, hk, hy.symm, fun j hj hjk he => Nat.find_min h hjk ⟨hj, he⟩⟩

noncomputable def steps (x : B) := Classical.choose (leg_exists p i x)

noncomputable def dest (x : B) := Classical.choose (Classical.choose_spec (leg_exists p i x))

lemma leg_spec (x : B) : Leg p i x (dest p i x) (steps p i x) :=
  Classical.choose_spec (Classical.choose_spec (leg_exists p i x))

lemma leg_unique {X Y : Type*} (p : Perm X) (i : Y ↪ X) {x y z : Y} {k l : ℕ} (h : Leg p i x y k) (g : Leg p i x z l) :
    k = l ∧ y = z := by
  have ht : k = l := le_antisymm (le_of_not_gt fun hl => h.2.2 l g.1 hl ⟨z, g.2.1.symm⟩)
    (le_of_not_gt fun hk => g.2.2 k h.1 hk ⟨y, h.2.1.symm⟩)
  subst l
  exact ⟨rfl, i.injective (h.2.1.symm.trans g.2.1)⟩

lemma dest_inj : Function.Injective (dest p i) := by
  intro x y he
  have hx := leg_spec p i x
  have hy := leg_spec p i y
  have hh : (p ^ steps p i x) (i x) = (p ^ steps p i y) (i y) := by rw [hx.2.1, hy.2.1, he]
  wlog hle : steps p i x ≤ steps p i y generalizing x y
  · exact (this he.symm hy hx hh.symm (by omega)).symm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, mul_apply, (p ^ steps p i x).injective.eq_iff] at hh
  rcases d with _ | d
  · simpa using i.injective hh
  · exact False.elim (hy.2.2 _ (by omega) (by have := hx.1; omega) ⟨x, hh⟩)

noncomputable def tour : Perm B := Equiv.ofBijective (dest p i) (Finite.injective_iff_bijective.mp (dest_inj p i))

lemma tour_leg (x : B) : Leg p i x (tour p i x) (steps p i x) := leg_spec p i x

lemma lift_path {x y : B} {k : ℕ} (hk : (p ^ k) (i x) = i y) : (tour p i).SameCycle x y := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      simpa using (i.injective (by simpa using hk)).sameCycle (tour p i)
    have hl := tour_leg p i x
    have hle : steps p i x ≤ k := le_of_not_gt fun ht => hl.2.2 _ (by omega) ht ⟨y, hk.symm⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, add_comm, pow_add, mul_apply, hl.2.1] at hk
    exact (ih d (by have := hl.1; omega) hk).of_apply_left

lemma tour_same {x y : B} : (tour p i).SameCycle x y ↔ p.SameCycle (i x) (i y) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp [SameCycle.rfl]
    | succ k ih =>
      rw [pow_succ', mul_apply]
      have hl := tour_leg p i (((tour p i) ^ k) x)
      rw [← hl.2.1]
      exact ih.pow_right
  · intro h
    obtain ⟨_, hk⟩ := h.exists_nat_pow_eq
    exact lift_path p i hk

-- Changing successors on the embedded set composes its first-return permutation on the right.
lemma tour_change (q : Perm A) (t : Perm B)
    (hin : ∀ x, q (i x) = p (i (t x))) (hout : ∀ z ∉ Set.range i, q z = p z) :
    tour q i = tour p i * t := by
  ext x
  have hl := tour_leg p i (t x)
  have aux (k : ℕ) (hk : k + 1 ≤ steps p i (t x)) :
      (q ^ (k + 1)) (i x) = (p ^ (k + 1)) (i (t x)) := by
    induction k with
    | zero => simpa using hin x
    | succ k ih =>
      rw [pow_succ', mul_apply, pow_succ' p, mul_apply, ih (by omega)]
      exact hout _ (hl.2.2 _ (by omega) (by omega))
  have aux' (k : ℕ) (hk : 0 < k) (hle : k ≤ steps p i (t x)) :
      (q ^ k) (i x) = (p ^ k) (i (t x)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact aux k hle
  apply (leg_unique q i (tour_leg q i x) (l := steps p i (t x)) (g := ?_)).2
  exact ⟨hl.1, (aux' _ hl.1 le_rfl).trans hl.2.1,
    fun j hj hjk => (aux' j hj hjk.le) ▸ hl.2.2 j hj hjk⟩

lemma reach_changed (q : Perm A) (hout : ∀ z ∉ Set.range i, q z = p z)
    {z : A} {b : B} (h : p.SameCycle z (i b)) : ∃ c, q.SameCycle z (i c) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  clear h
  induction k generalizing z with
  | zero => exact ⟨b, (show z = i b by simpa using hk).sameCycle _⟩
  | succ k ih =>
    by_cases hz : z ∈ Set.range i
    · obtain ⟨c, rfl⟩ := hz
      exact ⟨c, SameCycle.rfl⟩
    rw [pow_succ, mul_apply] at hk
    obtain ⟨c, hc⟩ := ih hk
    rw [← hout z hz] at hc
    exact ⟨c, hc.of_apply_left⟩

open OMA.S_arxiv_2103_05036
abbrev V (n : ℕ) := Fin n
abbrev Sys (n : ℕ) := V n → Perm (V n)
variable {n : ℕ}

def dp (r : Sys n) : Perm (V n × V n) where
  toFun := dartMap r
  invFun d := ((r d.1).symm d.2, d.1)
  left_inv d := by simp [dartMap]
  right_inv d := by simp [dartMap]

noncomputable def nbr (G : SimpleGraph (V n)) (v : V n) : Finset (V n) :=
  Finset.univ.filter (fun u => G.Adj v u)

lemma rot_at {G : SimpleGraph (V n)} {r : Sys n} (h : IsRotation G r) (v : V n) :
    (∀ z ∉ nbr G v, r v z = z) ∧
    ∀ x ∈ nbr G v, ∀ y ∈ nbr G v, (r v).SameCycle x y := by
  classical
  rcases h v with ⟨h1, hc⟩ | ⟨hs, he⟩
  · rw [h1]
    exact ⟨by simp, fun x hx y hy => (Finset.card_le_one.mp hc x hx y hy).sameCycle _⟩
  · change (r v).support = nbr G v at he
    rw [← he]
    exact ⟨fun _ hz => notMem_support.mp hz, fun _ hx _ hy => hs.sameCycle (mem_support.mp hx) (mem_support.mp hy)⟩

lemma rot_of {s : Finset (V n)} {p : Perm (V n)} (hfix : ∀ z ∉ s, p z = z)
    (hc : ∀ x ∈ s, ∀ y ∈ s, p.SameCycle x y) :
    (p = 1 ∧ s.card ≤ 1) ∨ (p.IsCycle ∧ p.support = s) := by
  classical
  have hsub : p.support ⊆ s := fun x hx => by
    by_contra h
    exact mem_support.mp hx (hfix x h)
  by_cases h : s.card ≤ 1
  · left
    refine ⟨?_, h⟩
    by_contra hn
    have hh := two_le_card_support_of_ne_one hn
    have := card_le_card hsub
    omega
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hn (x) (hx : x ∈ s) : p x ≠ x := by
      intro hh
      exact hab ((hc x hx a ha).eq_of_left hh |>.symm.trans ((hc x hx b hb).eq_of_left hh))
    exact Or.inr ⟨⟨a, hn a ha, fun y hy => hc a ha y (hsub (mem_support.mpr hy))⟩,
      Finset.Subset.antisymm hsub (fun x hx => mem_support.mpr (hn x hx))⟩

def vin (s : Finset (V n)) : s ↪ V n := Function.Embedding.subtype _
def din (v : V n) (s : Finset (V n)) : s ↪ V n × V n :=
  ⟨fun x => (x.1, v), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

noncomputable def twist (r : Sys n) (v : V n) {s : Finset (V n)} (t : Perm s) : Sys n :=
  Function.update r v (r v * ofSubtype (p := fun x => x ∈ s) t)

lemma twist_v (r : Sys n) (v : V n) {s : Finset (V n)} (t : Perm s) (x : s) :
    twist r v t v (vin s x) = r v (vin s (t x)) := by
  simp [twist, vin, ofSubtype_apply_of_mem _ x.2]

lemma twist_out (r : Sys n) (v : V n) {s : Finset (V n)} (t : Perm s) (z : V n) (hz : z ∉ s) :
    twist r v t v z = r v z := by
  simp [twist, ofSubtype_apply_of_not_mem _ hz]

lemma local_change (r : Sys n) (v : V n) {s : Finset (V n)} (t : Perm s) :
    tour (twist r v t v) (vin s) = tour (r v) (vin s) * t :=
  tour_change _ _ _ _ (twist_v r v t) (fun z hz => twist_out _ _ _ z (fun h => hz ⟨⟨_,h⟩, rfl⟩))

lemma dart_change (r : Sys n) (v : V n) {s : Finset (V n)} (t : Perm s) :
    tour (dp (twist r v t)) (din v s) = tour (dp r) (din v s) * t := by
  apply tour_change
  · intro x
    exact Prod.ext rfl (twist_v r v t x)
  · rintro ⟨a,b⟩ hz
    by_cases h : b = v
    · subst b
      exact Prod.ext rfl (twist_out r v t a (fun ha => hz ⟨⟨_,ha⟩,rfl⟩))
    · simp [dp, dartMap, twist, Function.update_of_ne h]

-- Twist the local rotation so that its first-return permutation becomes conjugate to the old one.
def conjugator (R g : Perm B) := R⁻¹ * g * R * g⁻¹

noncomputable def relabel (r : Sys n) (v : V n) {s : Finset (V n)} (g : Perm s) : Sys n :=
  twist r v (conjugator (tour (r v) (vin s)) g)

lemma local_relabel (r : Sys n) (v : V n) {s : Finset (V n)} (g : Perm s) :
    tour (relabel r v g v) (vin s) = g * tour (r v) (vin s) * g⁻¹ := by
  rw [relabel, local_change, conjugator]
  group

lemma relabel_rot {G : SimpleGraph (V n)} {r : Sys n} (hr : IsRotation G r)
    (v : V n) {s : Finset (V n)} (hs : s ⊆ nbr G v) (b : s) (g : Perm s) :
    IsRotation G (relabel r v g) := by
  classical
  intro w
  by_cases hw : w = v
  · subst w
    apply rot_of (s := nbr G v)
    · intro z hz
      exact (twist_out _ _ _ _ (fun h => hz (hs h))).trans ((rot_at hr v).1 z hz)
    · have reach (z) (hz : z ∈ nbr G v) := reach_changed (r v) (vin s) (relabel r v g v)
            (fun z hz => twist_out _ _ _ _ (fun h => hz ⟨⟨_,h⟩,rfl⟩))
            ((rot_at hr v).2 z hz (vin s b) (hs b.2))
      intro x hx y hy
      obtain ⟨a, ha⟩ := reach x hx
      obtain ⟨c, hc⟩ := reach y hy
      apply ha.trans (SameCycle.trans _ hc.symm)
      rw [← tour_same, local_relabel, sameCycle_conj, tour_same]
      exact (rot_at hr v).2 _ (hs (g⁻¹ a).2) _ (hs (g⁻¹ c).2)
  · simpa [relabel, twist, Function.update_of_ne hw] using hr w

lemma twist_comp (r : Sys n) (v : V n) {s : Finset (V n)} (g h : Perm s) :
    twist (twist r v g) v h = twist r v (g * h) := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [twist, mul_assoc]
  · simp [twist, Function.update_of_ne hw]

lemma relabel_inv (r : Sys n) (v : V n) {s : Finset (V n)} (g : Perm s) :
    relabel (relabel r v g) v g⁻¹ = r := by
  unfold relabel at *
  rw [local_change, twist_comp]
  unfold conjugator
  have h (R : Perm s) : (R⁻¹ * g * R * g⁻¹) *
      ((R * (R⁻¹ * g * R * g⁻¹))⁻¹ * g⁻¹ * (R * (R⁻¹ * g * R * g⁻¹)) * (g⁻¹)⁻¹) = 1 := by group
  rw [h]
  simp [twist]

-- The same twist acts on both first-return permutations, so their quotient is invariant.
noncomputable def origin (r : Sys n) (v : V n) (s : Finset (V n)) :=
  tour (r v) (vin s) * (tour (dp r) (din v s))⁻¹

lemma origin_relabel (r : Sys n) (v : V n) {s : Finset (V n)} (g : Perm s) :
    origin (relabel r v g) v s = origin r v s := by
  rw [origin, relabel, local_change, dart_change, origin]
  group

noncomputable def systems (G : SimpleGraph (V n)) := univ.filter (IsRotation G)

noncomputable def good (G : SimpleGraph (V n)) (v : V n) {s : Finset (V n)} (b : s) :=
  (systems G).filter (fun r => tour (dp r) (din v s) b = b)

noncomputable def encode (v : V n) {s : Finset (V n)} (b : s) (a : Sys n × s) : Sys n :=
  relabel a.1 v (swap (tour (a.1 v) (vin s) b) a.2)

-- When the dart tour fixes b, its old local successor is recovered from the invariant.
-- Its new local successor records y, making the change of rotation reversible.
lemma decode {G : SimpleGraph (V n)} (v : V n) {s : Finset (V n)} (hs : s ⊆ nbr G v)
    (b : s) (r : Sys n) (y : s) (hr : r ∈ good G v b) (hy : y ≠ b) :
    let q := encode v b (r,y)
    tour (q v) (vin s) b = y ∧ origin q v s b = tour (r v) (vin s) b ∧
      relabel q v (swap (origin q v s b) y) = r := by
  classical
  obtain ⟨hrot,hfix⟩ := mem_filter.mp hr
  have hsys := (mem_filter.mp hrot).2
  have hc : (tour (r v) (vin s)).SameCycle b y :=
    (tour_same ..).2 ((rot_at hsys v).2 _ (hs b.2) _ (hs y.2))
  have hne : tour (r v) (vin s) b ≠ b := fun h => hy (hc.eq_of_left h).symm
  have ho : origin (encode v b (r,y)) v s b = tour (r v) (vin s) b := by
    rw [encode, origin_relabel, origin, mul_apply]
    congr 1
    exact (tour (dp r) (din v s)).symm_apply_eq.mpr hfix.symm
  refine ⟨?_, ho, ?_⟩
  · simp [encode, local_relabel, mul_apply, swap_apply_of_ne_of_ne hne.symm hy.symm]
  · rw [ho]
    simpa [encode] using relabel_inv r v (swap (tour (r v) (vin s) b) y)

-- Each closing system has one encoding for every y distinct from b. Including the
-- original systems in the count gives the bound even when s has just one element.
lemma good_bound (G : SimpleGraph (V n)) (v : V n) {s : Finset (V n)} (hs : s ⊆ nbr G v)
    (b : s) : (good G v b).card * s.card ≤ 2 * (systems G).card := by
  classical
  have hi : ((good G v b) ×ˢ (univ.erase b)).card ≤ (systems G).card := by
    apply Finset.card_le_card_of_injOn (encode v b)
    · rintro ⟨r,y⟩ hr
      have h := (mem_filter.mp (mem_product.mp hr).1).1
      exact mem_filter.mpr ⟨mem_univ _, relabel_rot (mem_filter.mp h).2 v hs b _⟩
    · rintro ⟨r,y⟩ hr ⟨q,z⟩ hq he
      obtain ⟨ha,hb,hc⟩ := decode v hs b r y (mem_product.mp hr).1 (mem_erase.mp (mem_product.mp hr).2).1
      obtain ⟨hd,hf,hg⟩ := decode v hs b q z (mem_product.mp hq).1 (mem_erase.mp (mem_product.mp hq).2).1
      rw [he, hd] at ha
      subst z
      rw [he, hg] at hc
      exact Prod.ext hc.symm rfl
  rw [card_product, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_coe] at hi
  have hh := Finset.card_filter_le (systems G) (fun r => tour (dp r) (din v s) b = b)
  change (good G v b).card ≤ _ at hh
  have hp := Finset.card_pos.mpr ⟨_, b.2⟩
  calc
    _ = (good G v b).card * (s.card - 1 + 1) := by congr 1; omega
    _ ≤ _ := by rw [Nat.mul_add, mul_one]; omega

abbrev Dart (n : ℕ) := V n × V n
def code (d : Dart n) := d.1.val * n + d.2.val

lemma code_inj : Function.Injective (code (n := n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change a.val * n + b.val = c.val * n + d.val at h
  have h' := congrArg (· % n) h
  simp [Nat.add_comm (_ * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt d.isLt] at h'
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  exact Prod.ext (Fin.ext (by nlinarith [show b.val = d.val from h'])) (Fin.ext h')

noncomputable def reps (G : SimpleGraph (V n)) (r : Sys n) :=
  univ.filter (fun d : Dart n => G.Adj d.1 d.2 ∧
    ∀ k : ℕ, code d ≤ code (((dp r) ^ k) d))

lemma reps_faces (G : SimpleGraph (V n)) (r : Sys n) : (reps G r).card = faces G r := by
  unfold reps faces
  congr 1

lemma reps_unique {G : SimpleGraph (V n)} {r : Sys n} {d f : Dart n}
    (hd : d ∈ reps G r) (hf : f ∈ reps G r) (hc : (dp r).SameCycle d f) : d = f := by
  obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
  obtain ⟨l,hl⟩ := hc.symm.exists_nat_pow_eq
  exact code_inj (le_antisymm (hk ▸ (mem_filter.mp hd).2.2 k) (hl ▸ (mem_filter.mp hf).2.2 l))

lemma adj_on_face {G : SimpleGraph (V n)} {r : Sys n} (hr : IsRotation G r) {d f : Dart n}
    (hd : G.Adj d.1 d.2) (hf : (dp r).SameCycle d f) : G.Adj f.1 f.2 := by
  obtain ⟨k, rfl⟩ := hf.exists_nat_pow_eq
  clear hf
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [pow_succ', mul_apply]
    let a := ((dp r ^ k) d).1
    let b := ((dp r ^ k) d).2
    change G.Adj b (r b a)
    have ha : a ∈ nbr G b := by simpa [nbr, a, b] using ih.symm
    have hs : r b a ∈ nbr G b := by
      by_contra h
      have eq := (r b).injective ((rot_at hr b).1 _ h)
      exact h (eq.symm ▸ ha)
    simpa [nbr] using hs

def priority (e : Perm (V n)) (d : Dart n) := toLex (e d.2, e d.1)

lemma marker_exists (r : Sys n) (e : Perm (V n)) (d : Dart n) :
    ∃ f, (dp r).SameCycle d f ∧ ∀ z, (dp r).SameCycle d z → priority e z ≤ priority e f := by
  classical
  let o := univ.filter ((dp r).SameCycle d)
  have hd : d ∈ o := mem_filter.mpr ⟨mem_univ _, SameCycle.rfl⟩
  obtain ⟨f,hf,hm⟩ := o.exists_max_image (priority e) ⟨d,hd⟩
  exact ⟨f,(mem_filter.mp hf).2, fun z hz => hm z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩

noncomputable def marker (r : Sys n) (e : Perm (V n)) (d : Dart n) :=
  (marker_exists r e d).choose

noncomputable def tailSet (G : SimpleGraph (V n)) (e : Perm (V n)) (v u : V n) :=
  (nbr G v).filter fun w => e u ≤ e w

noncomputable def eligible (G : SimpleGraph (V n)) (e : Perm (V n)) :=
  univ.filter fun d : Dart n => d.1 ∈ nbr G d.2 ∧ e d.1 < e d.2

def Closes (G : SimpleGraph (V n)) (e : Perm (V n)) (r : Sys n) (d : Dart n) : Prop :=
  ∃ h : d.1 ∈ tailSet G e d.2 d.1,
    tour (dp r) (din d.2 (tailSet G e d.2 d.1)) ⟨d.1,h⟩ = ⟨d.1,h⟩

-- Mark the dart with largest head rank and then largest tail rank on each face.
-- Its next visit among the remaining darts at that head must be to the mark itself.
lemma marker_closes {G : SimpleGraph (V n)} {r : Sys n} (hr : IsRotation G r) (e : Perm (V n))
    {d : Dart n} (hd : d ∈ reps G r) :
    marker r e d ∈ (eligible G e).filter (Closes G e r) := by
  classical
  let f := marker r e d
  let u := f.1
  let v := f.2
  let s := tailSet G e v u
  obtain ⟨hf, hm⟩ := (marker_exists r e d).choose_spec
  change (dp r).SameCycle d f at hf
  change ∀ z, (dp r).SameCycle d z → priority e z ≤ priority e f at hm
  have hadj := adj_on_face hr (mem_filter.mp hd).2.1 hf
  have hvu : u ∈ nbr G v := by simpa [nbr, u,v] using hadj.symm
  have hle : e u ≤ e v := (Prod.Lex.toLex_le_toLex'.mp (hm ((dp r).symm f) hf.symm_apply_right)).1
  have hlt : e u < e v := lt_of_le_of_ne hle (fun h => hadj.ne (e.injective h))
  have hu : u ∈ s := mem_filter.mpr ⟨hvu,le_rfl⟩
  let b : s := ⟨u,hu⟩
  let c := tour (dp r) (din v s) b
  have hc : (dp r).SameCycle f (din v s c) := (tour_same (dp r) (din v s)).1
    (SameCycle.rfl.apply_right (f := tour (dp r) (din v s)) (x := b))
  have hu' : e c.val ≤ e u := (Prod.Lex.toLex_le_toLex'.mp (hm _ (hf.trans hc))).2 rfl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvu,hlt⟩, hu,
    Subtype.ext (e.injective (le_antisymm hu' (mem_filter.mp c.2).2))⟩

lemma faces_le {G : SimpleGraph (V n)} {r : Sys n} (hr : IsRotation G r) (e : Perm (V n)) :
    faces G r ≤ ((eligible G e).filter (Closes G e r)).card := by
  rw [← reps_faces]
  apply card_le_card_of_injOn (marker r e) (fun _ => marker_closes hr e)
  intro d hd f hf he
  apply reps_unique hd hf
  have h1 := (marker_exists r e d).choose_spec.1
  have h2 := (marker_exists r e f).choose_spec.1
  change (dp r).SameCycle d (marker r e d) at h1
  rw [he] at h1
  exact h1.trans h2.symm

lemma close_card_bound (G : SimpleGraph (V n)) (e : Perm (V n)) (d : Dart n)
    (hd : d ∈ eligible G e) :
    (((systems G).filter (fun r => Closes G e r d)).card : ℝ) ≤
      (systems G).card * (2 / ((tailSet G e d.2 d.1).card : ℝ)) := by
  classical
  let s := tailSet G e d.2 d.1
  have ha := (mem_filter.mp hd).2.1
  have hu : d.1 ∈ s := mem_filter.mpr ⟨ha,le_rfl⟩
  let b : s := ⟨d.1,hu⟩
  have he : (systems G).filter (fun r => Closes G e r d) = good G d.2 b := by
    apply filter_congr
    intro r _
    exact ⟨fun ⟨_,hh⟩ => hh, fun hh => ⟨hu,hh⟩⟩
  rw [he]
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,hu⟩
  change _ ≤ _ * (2 / (s.card : ℝ))
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm ((systems G).card : ℝ) 2]
  exact_mod_cast good_bound G d.2 (filter_subset _ _) b

lemma expected_cost (G : SimpleGraph (V n)) (e : Perm (V n)) :
    expFaces G ≤ ∑ d ∈ eligible G e, 2 / ((tailSet G e d.2 d.1).card : ℝ) := by
  classical
  let a := systems G
  let t := eligible G e
  have hc : ∑ r ∈ a, faces G r ≤ ∑ d ∈ t, (a.filter fun r => Closes G e r d).card := calc
    _ ≤ ∑ r ∈ a, (t.filter (Closes G e r)).card :=
      sum_le_sum fun r hr => faces_le (mem_filter.mp hr).2 e
    _ = _ := by simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
  change (∑ r ∈ a, (faces G r : ℝ)) / a.card ≤ _
  by_cases hz : a.card = 0
  · rw [hz]
    simp only [Nat.cast_zero, div_zero]
    exact sum_nonneg fun _ _ => by positivity
  have hp : (0 : ℝ) < a.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm, mul_sum]
  calc
    _ ≤ ∑ d ∈ t, ((a.filter fun r => Closes G e r d).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := sum_le_sum (fun d hd => close_card_bound G e d hd)

noncomputable def starSet (G : SimpleGraph (V n)) (v : V n) := insert v (nbr G v)
def above (e : Perm (V n)) (T : Finset (V n)) (u : V n) := T.filter fun w => e u < e w

noncomputable def charge (e : Perm (V n)) (T : Finset (V n)) (v : V n) : ℝ :=
  ∑ u ∈ T, if e u < e v then 2 / ((above e T u).card : ℝ) else 0

lemma above_card {G : SimpleGraph (V n)} {e : Perm (V n)} {v u : V n}
    (hu : u ∈ nbr G v) (hlt : e u < e v) :
    (above e (starSet G v) u).card = (tailSet G e v u).card := by
  classical
  let t := above e (nbr G v) u
  have ha : above e (starSet G v) u = insert v t := by
    simp [above, starSet, t, Finset.filter_insert, hlt]
  have hb : tailSet G e v u = insert u t := by
    ext w
    simp only [tailSet, t, above, mem_insert, mem_filter]
    constructor
    · rintro ⟨hw, h⟩
      rcases h.eq_or_lt with h | h
      · exact .inl (e.injective h.symm)
      · exact .inr ⟨hw,h⟩
    · rintro (rfl | ⟨hw,h⟩)
      · exact ⟨hu,le_rfl⟩
      · exact ⟨hw,h.le⟩
  have hv : v ∉ t := fun h => (by simpa [nbr] using (mem_filter.mp h).1)
  have hu' : u ∉ t := fun h => lt_irrefl _ (mem_filter.mp h).2
  simp [ha,hb,hv,hu']

lemma expected_charge (G : SimpleGraph (V n)) (e : Perm (V n)) :
    expFaces G ≤ ∑ v, charge e (starSet G v) v := by
  classical
  apply (expected_cost G e).trans_eq
  unfold eligible charge
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  have he : (univ.filter fun u : V n => u ∈ nbr G v ∧ e u < e v) =
      (starSet G v).filter fun u => e u < e v := by
    ext u
    simp only [mem_filter, mem_univ, true_and, starSet, mem_insert]
    grind
  rw [he, ← sum_filter]
  apply sum_congr rfl
  intro u hu
  obtain ⟨h,hlt⟩ := mem_filter.mp hu
  have hn : u ∈ nbr G v := (mem_insert.mp h).resolve_left (fun hh => hlt.ne (congrArg e hh))
  rw [above_card hn hlt]

-- Each u divides a total charge of two equally among the vertices above it in T.
lemma charge_all (e : Perm (V n)) (T : Finset (V n)) :
    ∑ v ∈ T, charge e T v ≤ T.card * 2 := by
  classical
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ T, (2 : ℝ) := by
      apply sum_le_sum
      intro u _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change ((above e T u).card : ℝ) * (2 / ((above e T u).card : ℝ)) ≤ 2
      by_cases hz : (above e T u).card = 0
      · simp [hz]
      · exact le_of_eq (by field_simp)
    _ = _ := by simp

lemma charge_swap (e : Perm (V n)) (T : Finset (V n)) {v w : V n} (hv : v ∈ T) (hw : w ∈ T) :
    charge (e * swap v w) T v = charge e T w := by
  classical
  let g := swap v w
  have hg (a : V n) : g a ∈ T ↔ a ∈ T := by
    by_cases ha : a = v
    · subst a; simp [g, hv,hw]
    by_cases hb : a = w
    · subst a; simp [g,hv,hw]
    simp [g, swap_apply_of_ne_of_ne ha hb]
  have hc u : (above (e * g) T u).card = (above e T (g u)).card := by
    apply Finset.card_nbij' g g
    · intro a ha
      exact mem_filter.mpr ⟨(hg a).2 (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · intro a ha
      refine mem_filter.mpr ⟨(hg a).2 (mem_filter.mp ha).1, ?_⟩
      simpa [g,mul_apply] using (mem_filter.mp ha).2
    · intro a _; simp [g]
    · intro a _; simp [g]
  unfold charge
  apply Finset.sum_nbij' g g
  · exact fun a ha => (hg a).2 ha
  · exact fun a ha => (hg a).2 ha
  · simp [g]
  · simp [g]
  · intro a _
    change (if e (g a) < e (g v) then 2 / ((above (e * g) T a).card : ℝ) else 0) = _
    rw [hc]
    simp [g]

lemma sum_charge_swap (T : Finset (V n)) {v w : V n} (hv : v ∈ T) (hw : w ∈ T) :
    ∑ e : Perm (V n), charge e T v = ∑ e : Perm (V n), charge e T w := by
  let f := Equiv.mulRight (swap v w)
  calc
    _ = ∑ e : Perm (V n), charge (f e) T v := (Equiv.sum_comp f (fun e => charge e T v)).symm
    _ = _ := sum_congr rfl (fun e _ => charge_swap e T hv hw)

-- Averaging over rank permutations gives every vertex of T the same expected charge.
lemma charge_avg (T : Finset (V n)) {v : V n} (hv : v ∈ T) :
    ∑ e : Perm (V n), charge e T v ≤ Fintype.card (Perm (V n)) * (2 : ℝ) := by
  classical
  have hp : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ⟨_,hv⟩
  apply le_of_mul_le_mul_left (a := (T.card : ℝ)) _ hp
  calc
    _ = ∑ w ∈ T, ∑ e : Perm (V n), charge e T v := by simp
    _ = ∑ w ∈ T, ∑ e : Perm (V n), charge e T w :=
      sum_congr rfl fun _ hw => sum_charge_swap T hv hw
    _ = _ := sum_comm
    _ ≤ ∑ _ : Perm (V n), (T.card : ℝ) * 2 := sum_le_sum fun e _ => charge_all e T
    _ = _ := by simp; ring

lemma bound (G : SimpleGraph (V n)) : expFaces G ≤ 2 * (n : ℝ) := by
  classical
  let m := Fintype.card (Perm (V n))
  have hp : (0 : ℝ) < m := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (m : ℝ)) _ hp
  calc
    _ = ∑ _ : Perm (V n), expFaces G := by simp [m]
    _ ≤ ∑ e : Perm (V n), ∑ v, charge e (starSet G v) v := sum_le_sum fun e _ => expected_charge G e
    _ = _ := sum_comm
    _ ≤ ∑ _ : V n, (m : ℝ) * 2 := sum_le_sum fun v _ => charge_avg _ (mem_insert_self ..)
    _ = _ := by simp [V]; ring

end RotBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05036.main := by
  exact ⟨2, fun _ G _ => RotBound.bound G⟩
