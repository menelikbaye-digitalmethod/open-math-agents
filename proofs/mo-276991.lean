import OMAStatements.S_mo_276991

/-!
# Every finite connected space is an open continuous image of the real line

The conjecture of https://mathoverflow.net/questions/276991 asks for a partition of `ℝ` whose
blocks have saturated closures and whose quotient is a given finite connected space `X`. Such a
partition is the same thing as the family of fibres of a continuous open surjection `f : ℝ → X`
(for an open continuous map the closure of a fibre is the preimage of the closure of the point,
and an open continuous surjection is a quotient map). So we construct such an `f`.

In a finite space the open sets are the sets closed under generalization, so everything is
governed by the specialization preorder `x ⤳ y`. A map `F : ℝ → X` is continuous and open iff at
every `t` the nearby values specialize to `F t`, and every neighbourhood of `t` takes every value
that specializes to `F t` (`IntAt`).

Step 1 (one point at a time, `construct_spec`). Fix a point `b`, its cluster `Cl b` (the points
equivalent to `b`) and the set `Dn b` of points strictly below it, and suppose that maps `h a`
are already available for `a ∈ Dn b`. Run the middle-third Cantor construction on `ℝ` (periodic
with period one, levels driven by tripling): a point whose orbit under tripling enters an open
middle third at level `n` is sent to `h (e n)` evaluated at `3 ^ (n + 2)` times the point, where
`e` enumerates `X` with every value taken at arbitrarily late levels; the points that never
escape form a Cantor set and are sent into the cluster of `b`, according to the first level at
which their orbit hits an integer. Every neighbourhood of a point of the Cantor set contains
whole gaps of every level class, and triadic points of every level, which gives openness there;
on the gaps the map is locally a rescaled copy of some `h a`.

Step 2 (`exists_family`). Induction on the number of points below `x` produces such a map `h x`
for every `x`, each one containing a rescaled copy of `h a` for every `a` strictly below `x`.

Step 3 (`step`, `exists_interior_surjection`). If `a` and `b` are comparable, a map that
eventually equals a reparametrisation of `h a` can be continued so that it eventually equals a
reparametrisation of `h b`, because one of the two contains a rescaled copy of the other. Since
`X` is connected, any two points are joined by a chain of comparable points, and walking along
such chains gives one map that covers all of `X`.
-/

open Topology Filter Set

namespace Mo276991Proof

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise form of being continuous and open, for maps into a finite space. -/
def IntAt (F : ℝ → X) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, F s ⤳ F t) ∧ ∀ N ∈ 𝓝 t, ∀ x, x ⤳ F t → x ∈ F '' N

lemma isOpen_spec [Finite X] (x : X) : IsOpen {z : X | z ⤳ x} := by
  rw [isOpen_iff_forall_specializes]
  intro a b hab hb
  exact hab.trans hb

lemma intAt_of [Finite X] {F : ℝ → X} (hc : Continuous F) (ho : IsOpenMap F) (t : ℝ) :
    IntAt F t := by
  refine ⟨?_, ?_⟩
  · exact hc.continuousAt.eventually ((isOpen_spec (F t)).mem_nhds specializes_rfl)
  · intro N hN x hx
    exact mem_of_mem_nhds (specializes_iff_nhds.mp hx (ho.image_mem_nhds hN))

lemma interior_of_intAt [Finite X] {F : ℝ → X} (h : ∀ t, IntAt F t) :
    Continuous F ∧ IsOpenMap F := by
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, isOpenMap_iff_nhds_le.2 fun t => ?_⟩
  · refine tendsto_def.2 fun S hS => ?_
    filter_upwards [(h t).1] with s hs
    show F s ∈ S
    exact mem_of_mem_nhds (specializes_iff_nhds.mp hs hS)
  · intro S hS
    have h1 : {z | z ⤳ F t} ⊆ S := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := (h t).2 _ hS z hz
      exact hs
    exact mem_of_superset ((isOpen_spec (F t)).mem_nhds specializes_rfl) h1

lemma IntAt.congr {F G : ℝ → X} {t : ℝ} (hG : IntAt G t) (hFG : F =ᶠ[𝓝 t] G) : IntAt F t := by
  have ht : F t = G t := hFG.eq_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hG.1, hFG] with s hs hs'
    rw [hs', ht]; exact hs
  · intro N hN x hx
    rw [ht] at hx
    obtain ⟨s, ⟨hsN, hs'⟩, rfl⟩ := hG.2 (N ∩ {s | F s = G s}) (inter_mem hN hFG) x hx
    exact ⟨s, hsN, hs'⟩

end Basic

/-! ### The middle-third pattern -/

/-- `x` lies in an open middle third `(k + 1/3, k + 2/3)`. -/
def P (x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + 1 / 3 < x ∧ x < k + 2 / 3

/-- `x` lies strictly within `1/3` of an integer. -/
def Gd (x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) - 1 / 3 < x ∧ x < k + 1 / 3

lemma isOpen_P : IsOpen {x | P x} := by
  have : {x | P x} = ⋃ k : ℤ, Ioo ((k : ℝ) + 1 / 3) (k + 2 / 3) := by
    ext x; simp [P]
  rw [this]; exact isOpen_iUnion fun _ => isOpen_Ioo

lemma isOpen_Gd : IsOpen {x | Gd x} := by
  have : {x | Gd x} = ⋃ k : ℤ, Ioo ((k : ℝ) - 1 / 3) (k + 1 / 3) := by
    ext x; simp [Gd]
  rw [this]; exact isOpen_iUnion fun _ => isOpen_Ioo

lemma P_add_int (x : ℝ) (z : ℤ) : P (x + z) ↔ P x := by
  constructor
  · rintro ⟨k, h1, h2⟩
    exact ⟨k - z, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k + z, by push_cast; linarith, by push_cast; linarith⟩

lemma not_P_of_near (x : ℝ) (z : ℤ) (h1 : (z : ℝ) - 1 / 3 ≤ x) (h2 : x ≤ z + 1 / 3) : ¬ P x := by
  rintro ⟨k, h3, h4⟩
  have h5 : (k : ℝ) < z := by linarith
  have h6 : (z : ℝ) < k + 1 := by linarith
  have h5' : k < z := by exact_mod_cast h5
  have h6' : z < k + 1 := by exact_mod_cast h6
  omega

lemma not_P_int (z : ℤ) : ¬ P (z : ℝ) :=
  not_P_of_near _ z (by linarith) (by linarith)

lemma Gd_not_P {x : ℝ} (h : Gd x) : ¬ P x := by
  obtain ⟨z, h1, h2⟩ := h
  exact not_P_of_near x z h1.le h2.le

lemma not_P_cases (x : ℝ) (h : ¬ P x) : Gd x ∨ ∃ z : ℤ, 3 * x = z := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  by_cases c1 : x < (⌊x⌋ : ℤ) + 1 / 3
  · left; exact ⟨⌊x⌋, by linarith, c1⟩
  by_cases c2 : x = (⌊x⌋ : ℤ) + 1 / 3
  · right; exact ⟨3 * ⌊x⌋ + 1, by push_cast; linarith⟩
  by_cases c3 : x < (⌊x⌋ : ℤ) + 2 / 3
  · exact absurd ⟨⌊x⌋, lt_of_le_of_ne (not_lt.mp c1) (Ne.symm c2), c3⟩ h
  by_cases c4 : x = (⌊x⌋ : ℤ) + 2 / 3
  · right; exact ⟨3 * ⌊x⌋ + 2, by push_cast; linarith⟩
  · left
    have := lt_of_le_of_ne (not_lt.mp c3) (Ne.symm c4)
    exact ⟨⌊x⌋ + 1, by push_cast; linarith, by push_cast; linarith⟩

lemma step3 (m : ℤ) (x : ℝ) (h1 : (m : ℝ) ≤ 3 * x) (h2 : 3 * x ≤ m + 1) (hm : m % 3 ≠ 1) :
    ¬ P x := by
  rintro ⟨k, h3, h4⟩
  have h5 : ((3 * k : ℤ) : ℝ) < m := by push_cast; linarith
  have h6 : (m : ℝ) < ((3 * k + 2 : ℤ) : ℝ) := by push_cast; linarith
  have h5' : 3 * k < m := by exact_mod_cast h5
  have h6' : m < 3 * k + 2 := by exact_mod_cast h6
  omega

section Dyn

variable {X : Type*}

/-- The levels at which the orbit of `t` under tripling falls into a middle third of type `D`. -/
def Esc (e : ℕ → X) (D : Set X) (t : ℝ) : Set ℕ := {n | P (3 ^ n * t) ∧ e n ∈ D}

/-- The levels at which the orbit of `t` under tripling is an integer. -/
def Tri (t : ℝ) : Set ℕ := {j | ∃ z : ℤ, (3 : ℝ) ^ j * t = z}

lemma Esc_add_one (e : ℕ → X) (D : Set X) (t : ℝ) : Esc e D (t + 1) = Esc e D t := by
  ext n
  show (P _ ∧ _) ↔ (P _ ∧ _)
  rw [show (3 : ℝ) ^ n * (t + 1) = 3 ^ n * t + ((3 ^ n : ℤ) : ℝ) by push_cast; ring, P_add_int]

lemma Tri_add_one (t : ℝ) : Tri (t + 1) = Tri t := by
  ext j
  show (∃ z : ℤ, _ = _) ↔ (∃ z : ℤ, _ = _)
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z - 3 ^ j, by push_cast; linarith⟩
  · rintro ⟨z, hz⟩
    exact ⟨z + 3 ^ j, by push_cast; linarith⟩

/-- Cylinders: around a point that never escapes there is, at every scale, a triadic interval
none of whose points escapes earlier than that scale. -/
lemma cyl (e : ℕ → X) (D : Set X) (t : ℝ) (ht : Esc e D t = ∅) (n : ℕ) :
    ∃ m : ℤ, (m : ℝ) ≤ 3 ^ n * t ∧ 3 ^ n * t ≤ m + 1 ∧
      ∀ s : ℝ, (m : ℝ) ≤ 3 ^ n * s → 3 ^ n * s ≤ m + 1 → ∀ i < n, i ∉ Esc e D s := by
  induction n with
  | zero =>
    exact ⟨⌊t⌋, by simpa using Int.floor_le t, by simpa using (Int.lt_floor_add_one t).le, by simp⟩
  | succ n ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    have hy : ∃ m' : ℤ, 3 * m ≤ m' ∧ m' ≤ 3 * m + 2 ∧ (m' : ℝ) ≤ 3 * (3 ^ n * t) ∧
        3 * (3 ^ n * t) ≤ m' + 1 ∧ (e n ∈ D → m' % 3 ≠ 1) := by
      by_cases c1 : 3 ^ n * t ≤ m + 1 / 3
      · exact ⟨3 * m, by omega, by omega, by push_cast; linarith, by push_cast; linarith,
          fun _ => by omega⟩
      by_cases c2 : (m : ℝ) + 2 / 3 ≤ 3 ^ n * t
      · exact ⟨3 * m + 2, by omega, by omega, by push_cast; linarith, by push_cast; linarith,
          fun _ => by omega⟩
      · refine ⟨3 * m + 1, by omega, by omega, by push_cast; linarith, by push_cast; linarith,
          fun hD => ?_⟩
        exfalso
        have : n ∈ Esc e D t := ⟨⟨m, by linarith, by linarith⟩, hD⟩
        rw [ht] at this; exact this
    obtain ⟨m', a1, a2, a3, a4, a5⟩ := hy
    have e1 : (3 : ℝ) ^ (n + 1) * t = 3 * (3 ^ n * t) := by ring
    refine ⟨m', by rw [e1]; exact a3, by rw [e1]; exact a4, ?_⟩
    intro s b1 b2 i hi
    have e2 : (3 : ℝ) ^ (n + 1) * s = 3 * (3 ^ n * s) := by ring
    rw [e2] at b1 b2
    have a1' : ((3 * m : ℤ) : ℝ) ≤ m' := by exact_mod_cast a1
    have a2' : (m' : ℝ) ≤ ((3 * m + 2 : ℤ) : ℝ) := by exact_mod_cast a2
    push_cast at a1' a2'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact h3 s (by linarith) (by linarith) i hi'
    · rintro ⟨hP, hD⟩
      exact step3 m' (3 ^ i * s) b1 b2 (a5 hD) hP

/-- A triadic rational `m / 3 ^ j` with `3 ∤ m` first becomes an integer at level `j`. -/
lemma sInf_Tri (m : ℤ) (j : ℕ) (hm : m % 3 ≠ 0) : sInf (Tri ((m : ℝ) / 3 ^ j)) = j := by
  have hmem : j ∈ Tri ((m : ℝ) / 3 ^ j) := ⟨m, by field_simp⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨z, hz⟩ := Nat.sInf_mem ⟨j, hmem⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  set i := sInf (Tri ((m : ℝ) / 3 ^ j)) with hi
  have h3 : (m : ℝ) = 3 ^ (d + 1) * z := by
    rw [← hz, hd]
    field_simp
    ring
  have h4 : m = 3 ^ (d + 1) * z := by exact_mod_cast h3
  rw [pow_succ] at h4
  have h5 : m = 3 * (3 ^ d * z) := by rw [h4]; ring
  generalize (3 : ℤ) ^ d * z = w at h5
  omega

open Classical in
/-- The map attached to a root with cluster `C` and strict lower part `D`: points that never
escape are sent into `C`; a point escaping at level `n` is sent to a rescaled copy of `h (e n)`. -/
noncomputable def construct (e : ℕ → X) (C D : Set X) (h : X → ℝ → X) (t : ℝ) : X :=
  if (Esc e D t).Nonempty then h (e (sInf (Esc e D t))) (3 ^ (sInf (Esc e D t) + 2) * t)
  else e (sInf {n | sInf (Tri t) ≤ n ∧ e n ∈ C})

lemma construct_gap (e : ℕ → X) (C D : Set X) (h : X → ℝ → X) (t : ℝ) (n : ℕ)
    (hn : n ∈ Esc e D t) (hlt : ∀ i < n, i ∉ Esc e D t) :
    construct e C D h t = h (e n) (3 ^ (n + 2) * t) := by
  have hs : sInf (Esc e D t) = n := by
    refine le_antisymm (Nat.sInf_le hn) ?_
    by_contra hc
    exact hlt _ (not_le.mp hc) (Nat.sInf_mem ⟨n, hn⟩)
  unfold construct
  rw [if_pos ⟨n, hn⟩, hs]

lemma construct_K (e : ℕ → X) (C D : Set X) (h : X → ℝ → X) (t : ℝ) (ht : Esc e D t = ∅) :
    construct e C D h t = e (sInf {n | sInf (Tri t) ≤ n ∧ e n ∈ C}) := by
  unfold construct
  rw [if_neg (by rw [ht]; exact Set.not_nonempty_empty)]

lemma gap_eventually (e : ℕ → X) (D : Set X) (t : ℝ) (n : ℕ)
    (hn : n ∈ Esc e D t) (hlt : ∀ i < n, i ∉ Esc e D t) :
    ∀ᶠ s in 𝓝 t, n ∈ Esc e D s ∧ ∀ i < n, i ∉ Esc e D s := by
  have hcont : ∀ i : ℕ, Continuous fun s : ℝ => (3 : ℝ) ^ i * s :=
    fun i => continuous_const.mul continuous_id
  have h1 : ∀ᶠ s in 𝓝 t, n ∈ Esc e D s := by
    have : ∀ᶠ s in 𝓝 t, P (3 ^ n * s) :=
      (hcont n).continuousAt.eventually (isOpen_P.mem_nhds hn.1)
    filter_upwards [this] with s hs
    exact ⟨hs, hn.2⟩
  have h2 : ∀ i ∈ Finset.range n, ∀ᶠ s in 𝓝 t, i ∉ Esc e D s := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    by_cases hD : e i ∈ D
    · have hnP : ¬ P (3 ^ i * t) := fun hP => hlt i hi' ⟨hP, hD⟩
      rcases not_P_cases _ hnP with hG | ⟨z, hz⟩
      · have : ∀ᶠ s in 𝓝 t, Gd (3 ^ i * s) :=
          (hcont i).continuousAt.eventually (isOpen_Gd.mem_nhds hG)
        filter_upwards [this] with s hs
        exact fun hmem => Gd_not_P hs hmem.1
      · exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi'
        have key : (3 : ℝ) ^ n * t = ((3 ^ d * z : ℤ) : ℝ) := by
          rw [hd]; push_cast; rw [← hz]; ring
        have hP := hn.1
        rw [key] at hP
        exact not_P_int _ hP
    · exact Filter.Eventually.of_forall fun s hmem => hD hmem.2
  filter_upwards [h1, (eventually_all_finset (Finset.range n)).2 h2] with s hs1 hs2
  exact ⟨hs1, fun i hi => hs2 i (Finset.mem_range.mpr hi)⟩

lemma cyl_dist (j : ℕ) (m : ℤ) (s t : ℝ) (hs1 : (m : ℝ) ≤ 3 ^ j * s) (hs2 : 3 ^ j * s ≤ m + 1)
    (ht1 : (m : ℝ) ≤ 3 ^ j * t) (ht2 : 3 ^ j * t ≤ m + 1) : |s - t| ≤ (1 / 3) ^ j := by
  have h3 : (0 : ℝ) < 3 ^ j := by positivity
  have h4 : 3 ^ j * |s - t| ≤ 1 := by
    rw [← abs_of_pos h3, ← abs_mul, mul_sub, abs_le]
    constructor <;> linarith
  calc |s - t| = (1 / 3) ^ j * (3 ^ j * |s - t|) := by
        rw [one_div, inv_pow]; field_simp
    _ ≤ (1 / 3) ^ j * 1 := by gcongr
    _ = (1 / 3) ^ j := mul_one _

lemma Esc_zero (e : ℕ → X) (D : Set X) : Esc e D 0 = ∅ := by
  ext n
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hP, -⟩
  rw [mul_zero] at hP
  exact not_P_int 0 (by simpa using hP)

end Dyn

section Construct

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- The specialization cluster of `b`. -/
def Cl (b : X) : Set X := {x | x ⤳ b ∧ b ⤳ x}

/-- The points strictly below `b` in the specialization preorder. -/
def Dn (b : X) : Set X := {x | x ⤳ b ∧ ¬ b ⤳ x}

theorem construct_spec (e : ℕ → X) (he : ∀ x n₀, ∃ n, n₀ ≤ n ∧ e n = x) (b : X)
    (h : X → ℝ → X)
    (hh : ∀ a, a ∈ Dn b → Continuous (h a) ∧ IsOpenMap (h a) ∧ Function.Periodic (h a) 1 ∧
        (∀ w, h a w ⤳ a) ∧ a ∈ range (h a)) :
    Continuous (construct e (Cl b) (Dn b) h) ∧ IsOpenMap (construct e (Cl b) (Dn b) h) ∧
      Function.Periodic (construct e (Cl b) (Dn b) h) 1 ∧
      (∀ w, construct e (Cl b) (Dn b) h w ⤳ b) ∧
      (∀ z, z ⤳ b → z ∈ range (construct e (Cl b) (Dn b) h)) ∧
      (∀ a, a ∈ Dn b → ∃ u l m : ℝ, 0 < l ∧
        ∀ᶠ w in 𝓝 u, construct e (Cl b) (Dn b) h w = h a (l * w + m)) := by
  set g := construct e (Cl b) (Dn b) h with hg
  -- values at points that never escape lie in the cluster
  have hKmem : ∀ t, Esc e (Dn b) t = ∅ → g t ∈ Cl b := by
    intro t ht
    have hne : {n | sInf (Tri t) ≤ n ∧ e n ∈ Cl b}.Nonempty := by
      obtain ⟨n, hn, hen⟩ := he b (sInf (Tri t))
      exact ⟨n, hn, by rw [hen]; exact ⟨specializes_rfl, specializes_rfl⟩⟩
    rw [hg, construct_K e _ _ h t ht]
    exact (Nat.sInf_mem hne).2
  have hrange : ∀ w, g w ⤳ b := by
    intro w
    by_cases hw : (Esc e (Dn b) w).Nonempty
    · have hmem := Nat.sInf_mem hw
      rw [hg, construct_gap e _ _ h w _ hmem (fun i hi => Nat.notMem_of_lt_sInf hi)]
      exact ((hh _ hmem.2).2.2.2.1 _).trans hmem.2.1
    · exact (hKmem w (Set.not_nonempty_iff_eq_empty.mp hw)).1
  have hgapform : ∀ t n, n ∈ Esc e (Dn b) t → (∀ i < n, i ∉ Esc e (Dn b) t) →
      ∀ᶠ s in 𝓝 t, g s = h (e n) (3 ^ (n + 2) * s) := by
    intro t n hn hlt
    filter_upwards [gap_eventually e (Dn b) t n hn hlt] with s hs
    exact construct_gap e _ _ h s n hs.1 hs.2
  have hscale : ∀ a, a ∈ Dn b → ∀ n : ℕ, ∀ t, IntAt (fun s => h a (3 ^ (n + 2) * s)) t := by
    intro a ha n t
    obtain ⟨hc, ho, -⟩ := hh a ha
    have hc' : Continuous fun s : ℝ => (3 : ℝ) ^ (n + 2) * s := continuous_const.mul continuous_id
    have ho' : IsOpenMap fun s : ℝ => (3 : ℝ) ^ (n + 2) * s :=
      (Homeomorph.mulLeft₀ ((3 : ℝ) ^ (n + 2)) (by positivity)).isOpenMap
    exact intAt_of (hc.comp hc') (ho.comp ho') t
  have hint : ∀ t, IntAt g t := by
    intro t
    by_cases ht : (Esc e (Dn b) t).Nonempty
    · have hmem := Nat.sInf_mem ht
      exact (hscale _ hmem.2 _ t).congr
        (hgapform t _ hmem (fun i hi => Nat.notMem_of_lt_sInf hi))
    · have ht' : Esc e (Dn b) t = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
      have hgt := hKmem t ht'
      refine ⟨Filter.Eventually.of_forall fun s => (hrange s).trans hgt.2, ?_⟩
      intro N hN x hx
      have hxb : x ⤳ b := hx.trans hgt.1
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
      obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
      by_cases hxD : b ⤳ x
      · -- a point of the cluster: use a triadic rational that never escapes
        obtain ⟨j, hj, hej⟩ := he x n₀
        obtain ⟨m, hm1, hm2, hm3⟩ := cyl e (Dn b) t ht' j
        obtain ⟨m', hm'1, hm'2⟩ : ∃ m' : ℤ, (m' = m ∨ m' = m + 1) ∧ m' % 3 ≠ 0 := by
          by_cases c : m % 3 = 0
          · exact ⟨m + 1, Or.inr rfl, by omega⟩
          · exact ⟨m, Or.inl rfl, c⟩
        have h3 : (0 : ℝ) < 3 ^ j := by positivity
        have hs0 : (3 : ℝ) ^ j * ((m' : ℝ) / 3 ^ j) = m' := by field_simp
        have hs1 : (m : ℝ) ≤ 3 ^ j * ((m' : ℝ) / 3 ^ j) := by
          rw [hs0]; rcases hm'1 with rfl | rfl
          · exact le_rfl
          · push_cast; linarith
        have hs2 : 3 ^ j * ((m' : ℝ) / 3 ^ j) ≤ m + 1 := by
          rw [hs0]; rcases hm'1 with rfl | rfl
          · linarith
          · push_cast; exact le_rfl
        refine ⟨(m' : ℝ) / 3 ^ j, hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          calc |(m' : ℝ) / 3 ^ j - t| ≤ (1 / 3) ^ j := cyl_dist j m _ t hs1 hs2 hm1 hm2
            _ ≤ (1 / 3) ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
            _ < ε := hn₀
        · have hesc : Esc e (Dn b) ((m' : ℝ) / 3 ^ j) = ∅ := by
            ext i
            simp only [mem_empty_iff_false, iff_false]
            by_cases hij : i < j
            · exact hm3 _ hs1 hs2 i hij
            · rintro ⟨hP, -⟩
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hij)
              have key : (3 : ℝ) ^ (j + d) * ((m' : ℝ) / 3 ^ j) = ((3 ^ d * m' : ℤ) : ℝ) := by
                push_cast; rw [pow_add]; field_simp
              rw [key] at hP
              exact not_P_int _ hP
          rw [hg, construct_K e _ _ h _ hesc, sInf_Tri m' j hm'2]
          have hjmem : j ∈ {n | j ≤ n ∧ e n ∈ Cl b} := ⟨le_rfl, by rw [hej]; exact ⟨hxb, hxD⟩⟩
          have : sInf {n | j ≤ n ∧ e n ∈ Cl b} = j :=
            le_antisymm (Nat.sInf_le hjmem) (Nat.sInf_mem ⟨j, hjmem⟩).1
          rw [this, hej]
      · -- a point strictly below `b`: use a gap of the right type
        have hxDn : x ∈ Dn b := ⟨hxb, hxD⟩
        obtain ⟨n, hn, hen⟩ := he x n₀
        obtain ⟨m, hm1, hm2, hm3⟩ := cyl e (Dn b) t ht' n
        obtain ⟨-, -, hper, -, w₀, hw₀⟩ := hh x hxDn
        have h3 : (0 : ℝ) < 3 ^ n := by positivity
        have hf0 := Int.fract_nonneg w₀
        have hf1 := Int.fract_lt_one w₀
        set s : ℝ := ((m : ℝ) + (Int.fract w₀ + 4) / 9) / 3 ^ n with hs
        have hs0 : (3 : ℝ) ^ n * s = m + (Int.fract w₀ + 4) / 9 := by rw [hs]; field_simp
        have hsE : n ∈ Esc e (Dn b) s := by
          refine ⟨⟨m, ?_, ?_⟩, by rw [hen]; exact hxDn⟩
          · rw [hs0]; linarith
          · rw [hs0]; linarith
        have hsl : ∀ i < n, i ∉ Esc e (Dn b) s :=
          hm3 s (by rw [hs0]; linarith) (by rw [hs0]; linarith)
        refine ⟨s, hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          calc |s - t| ≤ (1 / 3) ^ n :=
                cyl_dist n m s t (by rw [hs0]; linarith) (by rw [hs0]; linarith) hm1 hm2
            _ ≤ (1 / 3) ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
            _ < ε := hn₀
        · rw [hg, construct_gap e _ _ h s n hsE hsl, hen]
          have key : (3 : ℝ) ^ (n + 2) * s = w₀ + ((9 * m + 4 - ⌊w₀⌋ : ℤ) : ℝ) * 1 := by
            have : (3 : ℝ) ^ (n + 2) * s = 9 * (3 ^ n * s) := by ring
            rw [this, hs0]; push_cast
            have := Int.fract_add_floor w₀
            linarith
          rw [key, hper.int_mul _ w₀, hw₀]
  obtain ⟨hcont, hopen⟩ := interior_of_intAt hint
  refine ⟨hcont, hopen, ?_, hrange, ?_, ?_⟩
  · intro t
    show construct e (Cl b) (Dn b) h (t + 1) = construct e (Cl b) (Dn b) h t
    unfold construct
    rw [Esc_add_one, Tri_add_one]
    split_ifs with hne
    · have hmem := Nat.sInf_mem hne
      obtain ⟨-, -, hp, -⟩ := hh _ hmem.2
      have := (hp.nat_mul (3 ^ (sInf (Esc e (Dn b) t) + 2))) (3 ^ (sInf (Esc e (Dn b) t) + 2) * t)
      rw [← this]; congr 1; push_cast; ring
    · rfl
  · intro z hz
    have h0 := hKmem 0 (Esc_zero e (Dn b))
    obtain ⟨s, -, hs⟩ := (hint 0).2 univ univ_mem z (hz.trans h0.2)
    exact ⟨s, hs⟩
  · intro a ha
    obtain ⟨n, -, hen⟩ := he a 0
    obtain ⟨m, hm1, hm2, hm3⟩ := cyl e (Dn b) 0 (Esc_zero e (Dn b)) n
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have hu0 : (3 : ℝ) ^ n * (((m : ℝ) + 1 / 2) / 3 ^ n) = m + 1 / 2 := by field_simp
    have huE : n ∈ Esc e (Dn b) (((m : ℝ) + 1 / 2) / 3 ^ n) := by
      refine ⟨⟨m, ?_, ?_⟩, by rw [hen]; exact ha⟩
      · rw [hu0]; linarith
      · rw [hu0]; linarith
    have hul : ∀ i < n, i ∉ Esc e (Dn b) (((m : ℝ) + 1 / 2) / 3 ^ n) :=
      hm3 _ (by rw [hu0]; linarith) (by rw [hu0]; linarith)
    refine ⟨((m : ℝ) + 1 / 2) / 3 ^ n, 3 ^ (n + 2), 0, by positivity, ?_⟩
    filter_upwards [hgapform _ n huE hul] with w hw
    rw [hw, hen, add_zero]

end Construct

section Family

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- What is required of the map attached to the point `x`. -/
def Good (h : X → ℝ → X) (x : X) : Prop :=
  Continuous (h x) ∧ IsOpenMap (h x) ∧ Function.Periodic (h x) 1 ∧ (∀ w, h x w ⤳ x) ∧
    (∀ z, z ⤳ x → z ∈ range (h x)) ∧
    (∀ a, a ∈ Dn x → ∃ u l m : ℝ, 0 < l ∧ ∀ᶠ w in 𝓝 u, h x w = h a (l * w + m)) ∧
    (∀ y, y ∈ Cl x → h y = h x)

/-- The number of points specializing to `x`. -/
noncomputable def rk (x : X) : ℕ := {z : X | z ⤳ x}.ncard

lemma rk_lt {a x : X} (ha : a ∈ Dn x) : rk a < rk x := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  exact Set.ssubset_def.mpr ⟨fun z hz => hz.trans ha.1, fun hsub => ha.2 (hsub specializes_rfl)⟩

omit [Finite X] in
lemma cl_eq {x y : X} (hy : y ∈ Cl x) : Cl y = Cl x ∧ Dn y = Dn x ∧ rk y = rk x := by
  have h1 : ∀ z, z ⤳ y ↔ z ⤳ x := fun z => ⟨fun h => h.trans hy.1, fun h => h.trans hy.2⟩
  have h2 : ∀ z, y ⤳ z ↔ x ⤳ z := fun z => ⟨fun h => hy.2.trans h, fun h => hy.1.trans h⟩
  refine ⟨?_, ?_, ?_⟩
  · ext z; exact and_congr (h1 z) (h2 z)
  · ext z; exact and_congr (h1 z) (not_congr (h2 z))
  · unfold rk; congr 1; ext z; exact h1 z

theorem exists_family (e : ℕ → X) (he : ∀ x n₀, ∃ n, n₀ ≤ n ∧ e n = x) :
    ∃ h : X → ℝ → X, ∀ x, Good h x := by
  have key : ∀ n : ℕ, ∃ h : X → ℝ → X, ∀ x, rk x < n → Good h x := by
    intro n
    induction n with
    | zero => exact ⟨fun x _ => x, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih
      classical
      obtain ⟨h', hh'⟩ : ∃ h' : X → ℝ → X,
          ∀ x, h' x = if rk x < n then h x else construct e (Cl x) (Dn x) h := ⟨_, fun _ => rfl⟩
      refine ⟨h', fun x hx => ?_⟩
      have hlow : ∀ a, rk a < n → h' a = h a := fun a ha => by rw [hh', if_pos ha]
      by_cases hxn : rk x < n
      · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hh x hxn
        unfold Good
        rw [hlow x hxn]
        refine ⟨g1, g2, g3, g4, g5, ?_, ?_⟩
        · intro a ha
          rw [hlow a ((rk_lt ha).trans hxn)]
          exact g6 a ha
        · intro y hy
          rw [hlow y (by rw [(cl_eq hy).2.2]; exact hxn)]
          exact g7 y hy
      · have hD : ∀ a, a ∈ Dn x → rk a < n :=
          fun a ha => lt_of_lt_of_le (rk_lt ha) (Nat.lt_succ_iff.mp hx)
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := construct_spec e he x h (fun a ha => by
          obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := hh a (hD a ha)
          exact ⟨g1, g2, g3, g4, g5 a specializes_rfl⟩)
        have hx' : h' x = construct e (Cl x) (Dn x) h := by rw [hh', if_neg hxn]
        unfold Good
        rw [hx']
        refine ⟨c1, c2, c3, c4, c5, ?_, ?_⟩
        · intro a ha
          rw [hlow a (hD a ha)]
          exact c6 a ha
        · intro y hy
          rw [hh' y, if_neg (by rw [(cl_eq hy).2.2]; exact hxn), (cl_eq hy).1, (cl_eq hy).2.1]
  obtain ⟨M, hM⟩ := Finite.exists_le (fun x : X => rk x)
  obtain ⟨h, hh⟩ := key (M + 1)
  exact ⟨h, fun x => hh x (Nat.lt_succ_of_le (hM x))⟩

/-- `F` is continuous and open, covers `W` on a left half-line, and is a reparametrised copy of
`h a` on a right half-line. -/
def Inv (h : X → ℝ → X) (F : ℝ → X) (a : X) (W : Set X) : Prop :=
  (∀ t, IntAt F t) ∧ ∃ p α β : ℝ, 0 < α ∧ W ⊆ F '' Iic p ∧ ∀ t, p ≤ t → F t = h a (α * t + β)

lemma glue (h : X → ℝ → X) (hh : ∀ x, Good h x) (F : ℝ → X) (hF : ∀ t, IntAt F t) (W : Set X)
    (p p' α β : ℝ) (b : X) (hpp : p ≤ p') (hα : 0 < α) (hW : W ⊆ F '' Iic p)
    (hev : ∀ᶠ t in 𝓝 p', F t = h b (α * t + β)) :
    ∃ F', Inv h F' b (W ∪ {z | z ⤳ b}) := by
  classical
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := hh b
  have hGint : ∀ t, IntAt (fun t => h b (α * t + β)) t := by
    have hc : Continuous fun t : ℝ => α * t + β := by fun_prop
    have ho : IsOpenMap fun t : ℝ => α * t + β :=
      ((Homeomorph.mulLeft₀ α hα.ne').trans (Homeomorph.addRight β)).isOpenMap
    exact intAt_of (g1.comp hc) (g2.comp ho)
  have hα' : (0 : ℝ) < 1 / α := by positivity
  refine ⟨fun t => if t ≤ p' then F t else h b (α * t + β), ?_, p' + 1 / α, α, β, hα, ?_, ?_⟩
  · intro t
    rcases lt_trichotomy t p' with hlt | rfl | hgt
    · refine (hF t).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact if_pos (le_of_lt hs)
    · refine (hGint t).congr ?_
      filter_upwards [hev] with s hs
      by_cases c : s ≤ t
      · show (if s ≤ t then F s else h b (α * s + β)) = h b (α * s + β)
        rw [if_pos c, hs]
      · exact if_neg c
    · refine (hGint t).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact if_neg (not_le.mpr hs)
  · rintro z (hz | hz)
    · obtain ⟨s, hs, rfl⟩ := hW hz
      have hs' : s ≤ p := hs
      refine ⟨s, ?_, if_pos (le_trans hs' hpp)⟩
      show s ≤ p' + 1 / α
      linarith
    · obtain ⟨w, hw⟩ := g5 z hz
      have hk1 := Int.lt_floor_add_one (α * p' + β - w)
      have hk2 := Int.floor_le (α * p' + β - w)
      have hgt : p' < (w + (⌊α * p' + β - w⌋ + 1 : ℤ) - β) / α := by
        rw [lt_div_iff₀ hα]; push_cast; linarith
      refine ⟨(w + (⌊α * p' + β - w⌋ + 1 : ℤ) - β) / α, ?_, ?_⟩
      · show (w + (⌊α * p' + β - w⌋ + 1 : ℤ) - β) / α ≤ p' + 1 / α
        rw [div_le_iff₀ hα]
        have : (p' + 1 / α) * α = p' * α + 1 := by field_simp
        rw [this]; push_cast; linarith
      · show (if _ ≤ p' then _ else _) = z
        rw [if_neg (not_le.mpr hgt)]
        have : α * ((w + (⌊α * p' + β - w⌋ + 1 : ℤ) - β) / α) + β
            = w + ((⌊α * p' + β - w⌋ + 1 : ℤ) : ℝ) * 1 := by field_simp; ring
        rw [this, g3.int_mul _ w, hw]
  · intro t ht
    exact if_neg (not_le.mpr (by linarith))

lemma step (h : X → ℝ → X) (hh : ∀ x, Good h x) (F : ℝ → X) (a : X) (W : Set X)
    (hInv : Inv h F a W) (b : X) (hab : a ⤳ b ∨ b ⤳ a) :
    ∃ F', Inv h F' b (W ∪ {z | z ⤳ b}) := by
  obtain ⟨hF, p, α, β, hα, hW, hev⟩ := hInv
  have hevp : ∀ p' : ℝ, p < p' → ∀ᶠ t in 𝓝 p', F t = h a (α * t + β) := fun p' hp => by
    filter_upwards [Ioi_mem_nhds hp] with t ht using hev t (le_of_lt ht)
  by_cases h1 : a ⤳ b
  · by_cases h2 : b ⤳ a
    · -- same cluster
      have hab' : h a = h b := (hh b).2.2.2.2.2.2 a ⟨h1, h2⟩
      refine glue h hh F hF W p (p + 1) α β b (by linarith) hα hW ?_
      rw [← hab']; exact hevp _ (by linarith)
    · -- going up: `a` lies strictly below `b`
      obtain ⟨u, l, m, hl, hul⟩ := (hh b).2.2.2.2.2.1 a ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := exists_int_lt (l * u + m - β - α * p)
      have hpp : p < (l * u + m - β - k) / α := by rw [lt_div_iff₀ hα]; linarith
      refine glue h hh F hF W p ((l * u + m - β - k) / α) (α / l) ((β + k - m) / l) b hpp.le
        (by positivity) hW ?_
      have hlim : Tendsto (fun t : ℝ => α / l * t + (β + k - m) / l)
          (𝓝 ((l * u + m - β - k) / α)) (𝓝 u) := by
        have hc : Continuous fun t : ℝ => α / l * t + (β + k - m) / l := by fun_prop
        have := hc.tendsto ((l * u + m - β - k) / α)
        convert this using 2
        field_simp; ring
      filter_upwards [hevp _ hpp, hlim.eventually hul] with t ht1 ht2
      rw [ht1, ht2]
      have : l * (α / l * t + (β + k - m) / l) + m = α * t + β + (k : ℝ) * 1 := by
        field_simp; ring
      rw [this, (hh a).2.2.1.int_mul k]
  · -- going down: `b` lies strictly below `a`
    have h2 : b ⤳ a := hab.resolve_left h1
    obtain ⟨u, l, m, hl, hul⟩ := (hh a).2.2.2.2.2.1 b ⟨h2, h1⟩
    obtain ⟨k, hk⟩ := exists_int_gt (α * p + β - u)
    have hpp : p < (u + k - β) / α := by rw [lt_div_iff₀ hα]; linarith
    refine glue h hh F hF W p ((u + k - β) / α) (l * α) (l * (β - k) + m) b hpp.le
      (by positivity) hW ?_
    have hlim : Tendsto (fun t : ℝ => α * t + β - k) (𝓝 ((u + k - β) / α)) (𝓝 u) := by
      have hc : Continuous fun t : ℝ => α * t + β - k := by fun_prop
      have := hc.tendsto ((u + k - β) / α)
      convert this using 2
      field_simp; ring
    filter_upwards [hevp _ hpp, hlim.eventually hul] with t ht1 ht2
    rw [ht1]
    have e1 : h a (α * t + β) = h a (α * t + β - k) := by
      have := (hh a).2.2.1.int_mul k (α * t + β - k)
      rw [← this]; congr 1; ring
    rw [e1, ht2]; congr 1; ring

lemma chain [PreconnectedSpace X] (a s : X) :
    Relation.ReflTransGen (fun x y : X => x ⤳ y ∨ y ⤳ x) a s := by
  have hopen : IsOpen {s | Relation.ReflTransGen (fun x y : X => x ⤳ y ∨ y ⤳ x) a s} := by
    rw [isOpen_iff_forall_specializes]
    intro x y hxy hy
    exact Relation.ReflTransGen.tail hy (Or.inr hxy)
  have hclosed : IsClosed {s | Relation.ReflTransGen (fun x y : X => x ⤳ y ∨ y ⤳ x) a s} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_specializes]
    intro x y hxy hy hx
    exact hy (Relation.ReflTransGen.tail hx (Or.inl hxy))
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, Relation.ReflTransGen.refl⟩
  have hs : s ∈ {s | Relation.ReflTransGen (fun x y : X => x ⤳ y ∨ y ⤳ x) a s} := by
    rw [huniv]; trivial
  exact hs

theorem exists_interior_surjection [ConnectedSpace X] :
    ∃ f : ℝ → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  classical
  cases nonempty_fintype X
  obtain ⟨e, he⟩ : ∃ e : ℕ → X, ∀ x n₀, ∃ n, n₀ ≤ n ∧ e n = x := by
    obtain ⟨g, hg⟩ := exists_surjective_nat X
    refine ⟨fun n => g (Nat.unpair n).1, fun x n₀ => ?_⟩
    obtain ⟨i, hi⟩ := hg x
    exact ⟨Nat.pair i n₀, Nat.right_le_pair i n₀, by simp [hi]⟩
  obtain ⟨h, hh⟩ := exists_family e he
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hS : ∀ S : Finset X, ∃ F a W, Inv h F a W ∧ ∀ s ∈ S, s ∈ W := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨g1, g2, -⟩ := hh x₀
      exact ⟨h x₀, x₀, ∅, ⟨fun t => intAt_of g1 g2 t, 0, 1, 0, one_pos, empty_subset _,
        fun t _ => by simp⟩, by simp⟩
    | insert s S hs ih =>
      obtain ⟨F, a, W, hInv, hW⟩ := ih
      have hT : ∀ c, Relation.ReflTransGen (fun x y : X => x ⤳ y ∨ y ⤳ x) a c →
          ∃ F' W', Inv h F' c W' ∧ W ⊆ W' := by
        intro c hc
        induction hc with
        | refl => exact ⟨F, W, hInv, subset_rfl⟩
        | tail _ hbc ih =>
          obtain ⟨F', W', hInv', hsub⟩ := ih
          obtain ⟨F'', hInv''⟩ := step h hh F' _ W' hInv' _ hbc
          exact ⟨F'', _, hInv'', hsub.trans subset_union_left⟩
      obtain ⟨F', W', hInv', hsub⟩ := hT s (chain a s)
      obtain ⟨F'', hInv''⟩ := step h hh F' s W' hInv' s (Or.inl specializes_rfl)
      refine ⟨F'', s, _, hInv'', ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr specializes_rfl
      · exact Or.inl (hsub (hW y hy))
  obtain ⟨F, a, W, ⟨hF, p, α, β, hα, hWp, -⟩, hW⟩ := hS Finset.univ
  obtain ⟨hc, ho⟩ := interior_of_intAt hF
  refine ⟨F, hc, ho, fun x => ?_⟩
  obtain ⟨t, -, ht⟩ := hWp (hW x (Finset.mem_univ x))
  exact ⟨t, ht⟩

end Family

theorem final (X : Type) [TopologicalSpace X] [Finite X] [ConnectedSpace X] :
    ∃ P : Setoid ℝ,
      (∀ A ∈ P.classes, ∃ T : Set (Set ℝ), T ⊆ P.classes ∧ closure A = ⋃₀ T) ∧
        Nonempty (Quotient P ≃ₜ X) := by
  obtain ⟨f, hc, ho, hs⟩ := exists_interior_surjection (X := X)
  refine ⟨Setoid.ker f, ?_, ⟨(ho.isQuotientMap hc hs).homeomorph (f := ⟨f, hc⟩)⟩⟩
  rintro A ⟨a, rfl⟩
  refine ⟨{B | ∃ y ∈ closure {f a}, B = f ⁻¹' {y}}, ?_, ?_⟩
  · rintro B ⟨y, -, rfl⟩
    obtain ⟨a', rfl⟩ := hs y
    exact ⟨a', rfl⟩
  · have : {x | (Setoid.ker f) x a} = f ⁻¹' {f a} := rfl
    rw [this, ← ho.preimage_closure_eq_closure_preimage hc]
    ext x
    constructor
    · intro hx
      exact ⟨f ⁻¹' {f x}, ⟨f x, hx, rfl⟩, rfl⟩
    · rintro ⟨B, ⟨y, hy, rfl⟩, hxB⟩
      have : f x = y := hxB
      show f x ∈ closure {f a}
      rw [this]; exact hy

end Mo276991Proof

theorem OMA.solution : type_of% @OMA.S_mo_276991.main := by
  intro X _ _ _
  exact Mo276991Proof.final X
