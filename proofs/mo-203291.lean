import OMAStatements.S_mo_203291

namespace OMA.P_mo_203291

open OMA.S_mo_203291

/-! ### General graph helpers -/

/-- A graph is 3-colorable if it admits a proper vertex coloring with `Fin 3`. -/
private def Colorable3 {V : Type*} (A : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 3, ∀ u v, A.Adj u v → c u ≠ c v

/-- Every 4-critical finite graph (not 3-colorable, every vertex-deleted subgraph 3-colorable)
is a core. -/
private lemma isCore_of_fourCritical {n : ℕ} (A : SimpleGraph (Fin n))
    (hnot3 : ¬ Colorable3 A)
    (hdel : ∀ w : Fin n, ∃ c : Fin n → Fin 3, ∀ u v, u ≠ w → v ≠ w → A.Adj u v → c u ≠ c v) :
    IsCore A := by
  intro f
  rw [Finite.injective_iff_surjective]
  intro w
  by_contra hw
  obtain ⟨c, hc⟩ := hdel w
  apply hnot3
  refine ⟨fun v => c (f v), fun u v huv => ?_⟩
  have hu : f u ≠ w := fun h => hw ⟨u, h⟩
  have hv : f v ≠ w := fun h => hw ⟨v, h⟩
  exact hc (f u) (f v) hu hv (f.map_rel huv)

/-- Disjoint union of two simple graphs on `Fin a` and `Fin b`, indexed by `Fin (a + b)`. -/
private def disjUnion {a b : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)) :
    SimpleGraph (Fin (a + b)) where
  Adj u v :=
    if hu : u.val < a then
      if hv : v.val < a then A.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else
      if hv : v.val < a then False
      else B.Adj ⟨u.val - a, by omega⟩ ⟨v.val - a, by omega⟩
  symm.symm u v h := by
    by_cases hu : u.val < a <;> by_cases hv : v.val < a
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact A.symm.symm _ _ h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact B.symm.symm _ _ h
  loopless := ⟨fun u h => by
    by_cases hu : u.val < a
    · simp only [hu, ↓reduceDIte] at h; exact A.loopless.irrefl _ h
    · simp only [hu, ↓reduceDIte] at h; exact B.loopless.irrefl _ h⟩

private lemma disjUnion_adj_left {a b : ℕ} {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
    {u v : Fin (a + b)} (hu : u.val < a) (hv : v.val < a) :
    (disjUnion A B).Adj u v ↔ A.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  simp [disjUnion, hu, hv]

private lemma disjUnion_adj_right {a b : ℕ} {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
    {u v : Fin (a + b)} (hu : ¬ u.val < a) (hv : ¬ v.val < a) :
    (disjUnion A B).Adj u v ↔ B.Adj ⟨u.val - a, by omega⟩ ⟨v.val - a, by omega⟩ := by
  simp only [disjUnion, hu, hv, ↓reduceDIte]

private def disjInl {a b : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)) :
    A →g disjUnion A B where
  toFun u := ⟨u.val, by omega⟩
  map_rel' {u v} huv := by
    exact (disjUnion_adj_left u.isLt v.isLt).mpr huv

private def disjInr {a b : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)) :
    B →g disjUnion A B where
  toFun u := ⟨a + u.val, by omega⟩
  map_rel' {u v} huv := by
    have h1 : ¬ (a + u.val < a) := by omega
    have h2 : ¬ (a + v.val < a) := by omega
    refine (disjUnion_adj_right h1 h2).mpr ?_
    simpa using huv

private lemma disjUnion_adj_lt_iff {a b : ℕ} {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
    {u v : Fin (a + b)} (h : (disjUnion A B).Adj u v) :
    u.val < a ↔ v.val < a := by
  by_cases hu : u.val < a <;> by_cases hv : v.val < a
  · simp [hu, hv]
  · simp [disjUnion, hu, hv] at h
  · simp [disjUnion, hu, hv] at h
  · simp [hu, hv]

/-- A homomorphism from a connected nonempty graph into a disjoint union lands entirely
in one of the two components. -/
private lemma hom_into_disjUnion {n c d : ℕ} [NeZero n]
    {A : SimpleGraph (Fin n)} {C : SimpleGraph (Fin c)} {D : SimpleGraph (Fin d)}
    (hconn : A.Preconnected) (f : A →g disjUnion C D) :
    (∀ u, (f u).val < c) ∨ (∀ u, ¬ (f u).val < c) := by
  have hsame : ∀ u v : Fin n, (f u).val < c ↔ (f v).val < c := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (disjUnion_adj_lt_iff (f.map_rel hxy)).trans ih
  let u0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  by_cases h0 : (f u0).val < c
  · exact Or.inl fun u => (hsame u u0).mpr h0
  · exact Or.inr fun u hu => h0 ((hsame u u0).mp hu)

private lemma nonempty_hom_into_disjUnion {n c d : ℕ} [NeZero n]
    {A : SimpleGraph (Fin n)} {C : SimpleGraph (Fin c)} {D : SimpleGraph (Fin d)}
    (hconn : A.Preconnected) (f : A →g disjUnion C D) :
    Nonempty (A →g C) ∨ Nonempty (A →g D) := by
  rcases hom_into_disjUnion hconn f with hl | hr
  · exact Or.inl ⟨⟨fun u => ⟨(f u).val, hl u⟩,
      fun huv => (disjUnion_adj_left (hl _) (hl _)).mp (f.map_rel huv)⟩⟩
  · exact Or.inr ⟨⟨fun u => ⟨(f u).val - c, by have := (f u).isLt; have := hr u; omega⟩,
      fun huv => (disjUnion_adj_right (hr _) (hr _)).mp (f.map_rel huv)⟩⟩

/-- The disjoint union of two connected incomparable cores is a core. -/
private lemma isCore_disjUnion {a b : ℕ} [NeZero a] [NeZero b]
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
    (hconnA : A.Preconnected) (hconnB : B.Preconnected)
    (hcoreA : IsCore A) (hcoreB : IsCore B)
    (hAB : ¬ Nonempty (A →g B)) (hBA : ¬ Nonempty (B →g A)) :
    IsCore (disjUnion A B) := by
  intro f
  have hL : ∀ u : Fin a, (f (disjInl A B u)).val < a := by
    rcases hom_into_disjUnion hconnA (f.comp (disjInl A B)) with h | h
    · exact h
    · exfalso
      apply hAB
      exact ⟨⟨fun u => ⟨(f (disjInl A B u)).val - a,
        by have := (f (disjInl A B u)).isLt; have := h u; omega⟩,
        fun huv => (disjUnion_adj_right (h _) (h _)).mp ((f.comp (disjInl A B)).map_rel huv)⟩⟩
  have hR : ∀ u : Fin b, ¬ (f (disjInr A B u)).val < a := by
    rcases hom_into_disjUnion hconnB (f.comp (disjInr A B)) with h | h
    · exfalso
      apply hBA
      exact ⟨⟨fun u => ⟨(f (disjInr A B u)).val, h u⟩,
        fun huv => (disjUnion_adj_left (h _) (h _)).mp ((f.comp (disjInr A B)).map_rel huv)⟩⟩
    · exact h
  let fA : A →g A :=
    { toFun := fun u => ⟨(f (disjInl A B u)).val, hL u⟩
      map_rel' := fun huv =>
        (disjUnion_adj_left (hL _) (hL _)).mp ((f.comp (disjInl A B)).map_rel huv) }
  let fB : B →g B :=
    { toFun := fun u => ⟨(f (disjInr A B u)).val - a,
        by have := (f (disjInr A B u)).isLt; have := hR u; omega⟩
      map_rel' := fun huv =>
        (disjUnion_adj_right (hR _) (hR _)).mp ((f.comp (disjInr A B)).map_rel huv) }
  have hinjA : Function.Injective fA := hcoreA fA
  have hinjB : Function.Injective fB := hcoreB fB
  intro u v huv
  by_cases hu : u.val < a <;> by_cases hv : v.val < a
  · have hu' : u = disjInl A B ⟨u.val, hu⟩ := Fin.ext rfl
    have hv' : v = disjInl A B ⟨v.val, hv⟩ := Fin.ext rfl
    have hfeq : fA ⟨u.val, hu⟩ = fA ⟨v.val, hv⟩ := by
      apply Fin.ext
      change (f (disjInl A B ⟨u.val, hu⟩)).val = (f (disjInl A B ⟨v.val, hv⟩)).val
      rw [← hu', ← hv', huv]
    have hval := congrArg Fin.val (hinjA hfeq)
    exact Fin.ext hval
  · exfalso
    have hu' : u = disjInl A B ⟨u.val, hu⟩ := Fin.ext rfl
    have hv' : v = disjInr A B ⟨v.val - a, by omega⟩ := Fin.ext (by dsimp [disjInr]; omega)
    have h1 : (f u).val < a := hu' ▸ hL ⟨u.val, hu⟩
    have h2 : ¬ (f v).val < a := hv' ▸ hR ⟨v.val - a, by omega⟩
    exact h2 (huv ▸ h1)
  · exfalso
    have hu' : u = disjInr A B ⟨u.val - a, by omega⟩ := Fin.ext (by dsimp [disjInr]; omega)
    have hv' : v = disjInl A B ⟨v.val, hv⟩ := Fin.ext rfl
    have h1 : ¬ (f u).val < a := hu' ▸ hR ⟨u.val - a, by omega⟩
    have h2 : (f v).val < a := hv' ▸ hL ⟨v.val, hv⟩
    exact h1 (huv ▸ h2)
  · have hu' : u = disjInr A B ⟨u.val - a, by omega⟩ := Fin.ext (by dsimp [disjInr]; omega)
    have hv' : v = disjInr A B ⟨v.val - a, by omega⟩ := Fin.ext (by dsimp [disjInr]; omega)
    have hfeq : fB ⟨u.val - a, by omega⟩ = fB ⟨v.val - a, by omega⟩ := by
      apply Fin.ext
      change (f (disjInr A B ⟨u.val - a, by omega⟩)).val - a =
        (f (disjInr A B ⟨v.val - a, by omega⟩)).val - a
      rw [← hu', ← hv', huv]
    have hval := congrArg Fin.val (hinjB hfeq)
    dsimp at hval
    exact Fin.ext (by omega)

/-! ### Odd wheels `Wheel k` (`W5` and `W7`) -/

/-- The wheel graph on `k + 1` vertices: rim `0, ..., k - 1` forming `C_k` and apex `k`. -/
private def Wheel (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v :=
    u.val ≠ v.val ∧ (u.val = k ∨ v.val = k ∨ (u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)
  symm.symm u v h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun u h => h.1 rfl⟩

private instance (k : ℕ) : DecidableRel (Wheel k).Adj := fun u v => by
  dsimp [Wheel]; infer_instance

private lemma wheel_preconnected (k : ℕ) : (Wheel k).Preconnected := by
  intro u v
  let apex : Fin (k + 1) := ⟨k, by omega⟩
  have hu : (Wheel k).Reachable u apex := by
    by_cases h : u = apex
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Fin.ext heq), Or.inr (Or.inl rfl)⟩
  have hv : (Wheel k).Reachable v apex := by
    by_cases h : v = apex
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Fin.ext heq), Or.inr (Or.inl rfl)⟩
  exact hu.trans hv.symm

/-- An odd cycle `C_k` admits no proper 2-coloring. -/
private lemma no_two_coloring_odd_cycle {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1)
    (c : Fin k → Bool)
    (hc : ∀ i : Fin k, c i ≠ c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) : False := by
  have hstep : ∀ n : ℕ, c ⟨n % k, Nat.mod_lt _ (by omega)⟩ =
      xor (c ⟨0, by omega⟩) (decide (n % 2 = 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hne := hc ⟨n % k, Nat.mod_lt _ (by omega)⟩
      have hmod : (n % k + 1) % k = (n + 1) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hne' : c ⟨n % k, Nat.mod_lt _ (by omega)⟩ ≠
          c ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        simpa [hmod] using hne
      rw [ih] at hne'
      cases h0 : c ⟨0, by omega⟩ <;> cases h1 : c ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩ <;>
        by_cases hp : n % 2 = 1 <;> simp_all [show (n + 1) % 2 = 1 ↔ n % 2 ≠ 1 by omega]
  have hk0 := hstep k
  simp [Nat.mod_self, hodd] at hk0

private lemma add_one_mod_eq {x k : ℕ} (hx : x < k) :
    (x + 1) % k = if x + 1 = k then 0 else x + 1 := by
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma sub_mod_eq {u w k : ℕ} (hu : u < k) (hw : w < k) :
    (u + k - w) % k = if w ≤ u then u - w else u + k - w := by
  split_ifs with h
  · rw [show u + k - w = (u - w) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma wheel_not_colorable3 {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    ¬ Colorable3 (Wheel k) := by
  rintro ⟨c, hc⟩
  let apex : Fin (k + 1) := ⟨k, by omega⟩
  let b : Fin k → Bool := fun i => decide ((c ⟨i.val, by omega⟩).val = ((c apex).val + 1) % 3)
  apply no_two_coloring_odd_cycle hk hodd b
  intro i
  have hmod_lt : (i.val + 1) % k < k := Nat.mod_lt _ (by omega)
  let u : Fin (k + 1) := ⟨i.val, by omega⟩
  let v : Fin (k + 1) := ⟨(i.val + 1) % k, by omega⟩
  have hua : (Wheel k).Adj u apex := ⟨by dsimp [u, apex]; omega, Or.inr (Or.inl rfl)⟩
  have hva : (Wheel k).Adj v apex := ⟨by dsimp [v, apex]; omega, Or.inr (Or.inl rfl)⟩
  have huv : (Wheel k).Adj u v := by
    refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
    dsimp [u, v]
    rw [add_one_mod_eq i.isLt]
    split_ifs <;> omega
  have h1 : (c u).val ≠ (c apex).val := fun h => hc u apex hua (Fin.ext h)
  have h2 : (c v).val ≠ (c apex).val := fun h => hc v apex hva (Fin.ext h)
  have h3 : (c u).val ≠ (c v).val := fun h => hc u v huv (Fin.ext h)
  have hu3 := (c u).isLt
  have hv3 := (c v).isLt
  have ha3 := (c apex).isLt
  dsimp [b]
  intro heq
  have hiff : ((c u).val = ((c apex).val + 1) % 3) ↔ ((c v).val = ((c apex).val + 1) % 3) := by
    simpa [decide_eq_decide] using heq
  omega

private lemma wheel_del_colorable3 {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    ∀ w : Fin (k + 1), ∃ c : Fin (k + 1) → Fin 3,
      ∀ u v, u ≠ w → v ≠ w → (Wheel k).Adj u v → c u ≠ c v := by
  intro w
  by_cases hw : w.val = k
  · -- Deleting the apex leaves the odd cycle `C_k`
    refine ⟨fun u => if u.val = k - 1 then ⟨2, by omega⟩ else ⟨u.val % 2, by omega⟩, ?_⟩
    intro u v hu hv huv hceq
    have hu' : u.val < k := by
      have := u.isLt; exact lt_of_le_of_ne (by omega) (fun h => hu (Fin.ext (by omega)))
    have hv' : v.val < k := by
      have := v.isLt; exact lt_of_le_of_ne (by omega) (fun h => hv (Fin.ext (by omega)))
    have hval := congrArg Fin.val hceq
    dsimp only at hval
    rcases huv with ⟨hne, h1 | h2 | h3 | h4⟩
    · omega
    · omega
    · rw [add_one_mod_eq hu'] at h3
      by_cases huc : u.val = k - 1 <;> by_cases hvc : v.val = k - 1 <;>
        simp only [huc, hvc, ↓reduceIte] at hval <;> split_ifs at h3 <;> omega
    · rw [add_one_mod_eq hv'] at h4
      by_cases huc : u.val = k - 1 <;> by_cases hvc : v.val = k - 1 <;>
        simp only [huc, hvc, ↓reduceIte] at hval <;> split_ifs at h4 <;> omega
  · -- Deleting a rim vertex `w < k` leaves an apex + path of length `k - 1`
    have hwlt : w.val < k := by have := w.isLt; omega
    refine ⟨fun u => if u.val = k then ⟨2, by omega⟩
      else ⟨((u.val + k - w.val) % k - 1) % 2, by omega⟩, ?_⟩
    intro u v hu hv huv hceq
    have huw : u.val ≠ w.val := fun h => hu (Fin.ext h)
    have hvw : v.val ≠ w.val := fun h => hv (Fin.ext h)
    have hval := congrArg Fin.val hceq
    dsimp only at hval
    by_cases huk : u.val = k
    · have hvlt : v.val < k := by have := v.isLt; have := huv.1; omega
      simp only [huk, show v.val ≠ k by omega, ↓reduceIte] at hval
      omega
    · by_cases hvk : v.val = k
      · simp only [huk, hvk, ↓reduceIte] at hval
        omega
      · have hult : u.val < k := by have := u.isLt; omega
        have hvlt : v.val < k := by have := v.isLt; omega
        simp only [huk, hvk, ↓reduceIte] at hval
        rw [sub_mod_eq hult hwlt, sub_mod_eq hvlt hwlt] at hval
        rcases huv with ⟨hne, h1 | h2 | h3 | h4⟩
        · omega
        · omega
        · rw [add_one_mod_eq hult] at h3
          split_ifs at h3 hval <;> omega
        · rw [add_one_mod_eq hvlt] at h4
          split_ifs at h4 hval <;> omega

private lemma wheel_isCore {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) : IsCore (Wheel k) :=
  isCore_of_fourCritical (Wheel k) (wheel_not_colorable3 hk hodd) (wheel_del_colorable3 hk hodd)

/-- If every open neighborhood in `B` is 2-colorable, no odd wheel maps to `B`. -/
private lemma no_hom_wheel_of_bipartite_nhd {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1)
    {V : Type*} {B : SimpleGraph V}
    (hbip : ∀ u : V, ∃ c : V → Bool, ∀ x y, B.Adj u x → B.Adj u y → B.Adj x y → c x ≠ c y) :
    ¬ Nonempty (Wheel k →g B) := by
  rintro ⟨f⟩
  let apex : Fin (k + 1) := ⟨k, by omega⟩
  obtain ⟨col, hcol⟩ := hbip (f apex)
  apply no_two_coloring_odd_cycle hk hodd (fun i => col (f ⟨i.val, by omega⟩))
  intro i
  have hmod_lt : (i.val + 1) % k < k := Nat.mod_lt _ (by omega)
  let u : Fin (k + 1) := ⟨i.val, by omega⟩
  let v : Fin (k + 1) := ⟨(i.val + 1) % k, by omega⟩
  have hua : (Wheel k).Adj apex u := ⟨by dsimp [u, apex]; omega, Or.inl rfl⟩
  have hva : (Wheel k).Adj apex v := ⟨by dsimp [v, apex]; omega, Or.inl rfl⟩
  have huv : (Wheel k).Adj u v := by
    refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
    dsimp [u, v]
    rw [add_one_mod_eq i.isLt]
    split_ifs <;> omega
  exact hcol (f u) (f v) (f.map_rel hua) (f.map_rel hva) (f.map_rel huv)

/-- For `k ≥ 5`, the rim of `Wheel k` is triangle-free. -/
private lemma wheel_rim_triangle_free {k : ℕ} (hk : 5 ≤ k)
    {a b c : Fin (k + 1)} (ha : a.val < k) (hb : b.val < k) (hc : c.val < k)
    (hab : (Wheel k).Adj a b) (hbc : (Wheel k).Adj b c) (hac : (Wheel k).Adj a c) : False := by
  have hab' : (a.val + 1) % k = b.val ∨ (b.val + 1) % k = a.val := by
    rcases hab with ⟨_, h1 | h2 | h3 | h4⟩ <;> [omega; omega; exact Or.inl h3; exact Or.inr h4]
  have hbc' : (b.val + 1) % k = c.val ∨ (c.val + 1) % k = b.val := by
    rcases hbc with ⟨_, h1 | h2 | h3 | h4⟩ <;> [omega; omega; exact Or.inl h3; exact Or.inr h4]
  have hac' : (a.val + 1) % k = c.val ∨ (c.val + 1) % k = a.val := by
    rcases hac with ⟨_, h1 | h2 | h3 | h4⟩ <;> [omega; omega; exact Or.inl h3; exact Or.inr h4]
  rw [add_one_mod_eq ha, add_one_mod_eq hb] at hab'
  rw [add_one_mod_eq hb, add_one_mod_eq hc] at hbc'
  rw [add_one_mod_eq ha, add_one_mod_eq hc] at hac'
  rcases hab' with h1 | h1 <;> rcases hbc' with h2 | h2 <;> rcases hac' with h3 | h3 <;>
    split_ifs at h1 h2 h3 <;> omega

/-- If every independent set in `A` leaves a triangle in `A`, then `A` has no hom to `Wheel k`
for `k ≥ 5`. -/
private lemma no_hom_to_wheel_of_triangle_compl {n k : ℕ} (hk : 5 ≤ k)
    {A : SimpleGraph (Fin n)}
    (htri : ∀ S : Finset (Fin n),
      (∀ x ∈ S, ∀ y ∈ S, ¬ A.Adj x y) →
      ∃ a b c : Fin n, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ A.Adj a b ∧ A.Adj b c ∧ A.Adj a c) :
    ¬ Nonempty (A →g Wheel k) := by
  rintro ⟨f⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun v => (f v).val = k)
  have hind : ∀ x ∈ S, ∀ y ∈ S, ¬ A.Adj x y := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact (f.map_rel hxy).1 (by omega)
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := htri S hind
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  exact wheel_rim_triangle_free hk
    (by have := (f a).isLt; omega)
    (by have := (f b).isLt; omega)
    (by have := (f c).isLt; omega)
    (f.map_rel hab) (f.map_rel hbc) (f.map_rel hac)

/-- There is no graph homomorphism from `Wheel 5` to `Wheel 7`. -/
private lemma no_hom_W5_W7 : ¬ Nonempty (Wheel 5 →g Wheel 7) := by
  rintro ⟨f⟩
  let apex5 : Fin 6 := ⟨5, by omega⟩
  have hapex : (f apex5).val = 7 := by
    by_contra hne
    have hlt : (f apex5).val < 7 := by have := (f apex5).isLt; omega
    apply no_two_coloring_odd_cycle (by omega : 3 ≤ 5) (by omega : 5 % 2 = 1)
      (fun i => decide ((f ⟨i.val, by omega⟩).val = 7))
    intro i
    let u : Fin 6 := ⟨i.val, by omega⟩
    let v : Fin 6 := ⟨(i.val + 1) % 5, by omega⟩
    have hua : (Wheel 5).Adj apex5 u := ⟨by dsimp [u, apex5]; omega, Or.inl rfl⟩
    have hva : (Wheel 5).Adj apex5 v := ⟨by dsimp [v, apex5]; omega, Or.inl rfl⟩
    have huv : (Wheel 5).Adj u v := ⟨by dsimp [u, v]; omega, Or.inr (Or.inr (Or.inl rfl))⟩
    have hfa := f.map_rel hua
    have hfb := f.map_rel hva
    have hfab := f.map_rel huv
    intro heq
    have hiff : ((f u).val = 7) ↔ ((f v).val = 7) := by simpa [decide_eq_decide] using heq
    by_cases h7 : (f u).val = 7
    · exact hfab.1 (by omega)
    · have hv7 : (f v).val ≠ 7 := fun h => h7 (hiff.mpr h)
      exact wheel_rim_triangle_free (by omega : 5 ≤ 7) hlt
        (by have := (f u).isLt; omega) (by have := (f v).isLt; omega)
        hfa hfab hfb
  let g : Fin 5 → ℕ := fun i => (f ⟨i.val, by omega⟩).val
  have hglt : ∀ i : Fin 5, g i < 7 := by
    intro i
    have h := (f.map_rel (show (Wheel 5).Adj ⟨i.val, by omega⟩ apex5 from
      ⟨by dsimp [apex5]; omega, Or.inr (Or.inl rfl)⟩)).1
    have := (f ⟨i.val, by omega⟩).isLt
    dsimp [g]
    omega
  have hadj : ∀ i : Fin 5,
      (g i + 1) % 7 = g ⟨(i.val + 1) % 5, by omega⟩ ∨
      (g ⟨(i.val + 1) % 5, by omega⟩ + 1) % 7 = g i := by
    intro i
    have hi : (Wheel 5).Adj ⟨i.val, by omega⟩ ⟨(i.val + 1) % 5, by omega⟩ :=
      ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inl rfl))⟩
    have hf := f.map_rel hi
    have h1 := hglt i
    have h2 := hglt ⟨(i.val + 1) % 5, by omega⟩
    rcases hf with ⟨_, h | h | h | h⟩ <;> dsimp [g] at h1 h2 ⊢ <;> omega
  let step : Fin 5 → ℤ := fun i =>
    if (g i + 1) % 7 = g ⟨(i.val + 1) % 5, by omega⟩ then 1 else -1
  have hstep_mod : ∀ i : Fin 5,
      7 ∣ ((g ⟨(i.val + 1) % 5, by omega⟩ : ℤ) - (g i : ℤ) - step i) := by
    intro i
    have h1 := hglt i
    have h2 := hglt ⟨(i.val + 1) % 5, by omega⟩
    have ha := hadj i
    dsimp [step]
    split_ifs with h
    · by_cases h6 : g i = 6
      · have hg2 : g ⟨(i.val + 1) % 5, by omega⟩ = 0 := by omega
        refine ⟨-1, by omega⟩
      · have hg2 : g ⟨(i.val + 1) % 5, by omega⟩ = g i + 1 := by omega
        refine ⟨0, by omega⟩
    · have hb : (g ⟨(i.val + 1) % 5, by omega⟩ + 1) % 7 = g i := by tauto
      by_cases h6 : g ⟨(i.val + 1) % 5, by omega⟩ = 6
      · have hg1 : g i = 0 := by omega
        refine ⟨1, by omega⟩
      · have hg1 : g i = g ⟨(i.val + 1) % 5, by omega⟩ + 1 := by omega
        refine ⟨0, by omega⟩
  have h0 : 7 ∣ ((g 1 : ℤ) - (g 0 : ℤ) - step 0) := hstep_mod 0
  have h1 : 7 ∣ ((g 2 : ℤ) - (g 1 : ℤ) - step 1) := hstep_mod 1
  have h2 : 7 ∣ ((g 3 : ℤ) - (g 2 : ℤ) - step 2) := hstep_mod 2
  have h3 : 7 ∣ ((g 4 : ℤ) - (g 3 : ℤ) - step 3) := hstep_mod 3
  have h4 : 7 ∣ ((g 0 : ℤ) - (g 4 : ℤ) - step 4) := hstep_mod 4
  have hsum : 7 ∣ -(step 0 + step 1 + step 2 + step 3 + step 4) := by
    have hcomb := dvd_add (dvd_add (dvd_add (dvd_add h0 h1) h2) h3) h4
    have heq :
        ((((g 1 : ℤ) - (g 0 : ℤ) - step 0) + ((g 2 : ℤ) - (g 1 : ℤ) - step 1)) +
          ((g 3 : ℤ) - (g 2 : ℤ) - step 2)) + ((g 4 : ℤ) - (g 3 : ℤ) - step 3) +
          ((g 0 : ℤ) - (g 4 : ℤ) - step 4) =
        -(step 0 + step 1 + step 2 + step 3 + step 4) := by ring
    rwa [heq] at hcomb
  have hs : ∀ i : Fin 5, step i = 1 ∨ step i = -1 := by
    intro i; dsimp [step]; split_ifs <;> simp
  rcases hs 0 with e0 | e0 <;> rcases hs 1 with e1 | e1 <;>
    rcases hs 2 with e2 | e2 <;> rcases hs 3 with e3 | e3 <;>
    rcases hs 4 with e4 | e4 <;>
    simp [e0, e1, e2, e3, e4] at hsum

/-! ### Circular clique `K72` (`K_{7/2}` on `Fin 7`) -/

private def K72 : SimpleGraph (Fin 7) where
  Adj u v := 2 ≤ (u.val + 7 - v.val) % 7 ∧ (u.val + 7 - v.val) % 7 ≤ 5
  symm.symm u v h := by have := u.isLt; have := v.isLt; omega
  loopless := ⟨fun u h => by have := u.isLt; omega⟩

private instance : DecidableRel K72.Adj := fun u v => by
  dsimp [K72]; infer_instance

private lemma K72_preconnected : K72.Preconnected := by
  have h0 : ∀ u : Fin 7, K72.Reachable u 0 := by
    intro u
    fin_cases u
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (show K72.Adj 1 3 by decide)).trans
        (SimpleGraph.Adj.reachable (show K72.Adj 3 0 by decide))
    · exact SimpleGraph.Adj.reachable (show K72.Adj 2 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K72.Adj 3 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K72.Adj 4 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K72.Adj 5 0 by decide)
    · exact (SimpleGraph.Adj.reachable (show K72.Adj 6 2 by decide)).trans
        (SimpleGraph.Adj.reachable (show K72.Adj 2 0 by decide))
  intro u v
  exact (h0 u).trans (h0 v).symm

/-- Every independent set in `K72` is contained in two consecutive cyclic vertices `{x, x + 1}`. -/
private lemma K72_indep_subset_pair (S : Finset (Fin 7))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K72.Adj x y) :
    ∃ x : Fin 7, ∀ y ∈ S, (y.val + 7 - x.val) % 7 < 2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let prev : Fin 7 := ⟨(a.val + 6) % 7, by omega⟩
    by_cases hp : prev ∈ S
    · refine ⟨prev, fun y hy => ?_⟩
      have hya := hind y hy a ha
      have hyp := hind y hy prev hp
      simp only [K72, prev] at hya hyp ⊢
      have := a.isLt; have := y.isLt
      omega
    · refine ⟨a, fun y hy => ?_⟩
      have hya := hind y hy a ha
      have hyp : y ≠ prev := fun h => hp (h ▸ hy)
      have hpv : y.val ≠ (a.val + 6) % 7 := fun h => hyp (Fin.ext h)
      simp only [K72] at hya
      have := a.isLt; have := y.isLt
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

private lemma K72_indep_card_le_two (S : Finset (Fin 7))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K72.Adj x y) : S.card ≤ 2 := by
  obtain ⟨x, hx⟩ := K72_indep_subset_pair S hind
  have hsub : S ⊆ {x, ⟨(x.val + 1) % 7, by omega⟩} := by
    intro y hy
    have h := hx y hy
    have := x.isLt; have := y.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : y.val = x.val
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma K72_triangle_compl (S : Finset (Fin 7))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K72.Adj x y) :
    ∃ a b c : Fin 7, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ K72.Adj a b ∧ K72.Adj b c ∧ K72.Adj a c := by
  obtain ⟨x, hx⟩ := K72_indep_subset_pair S hind
  refine ⟨⟨(x.val + 2) % 7, by omega⟩, ⟨(x.val + 4) % 7, by omega⟩,
    ⟨(x.val + 6) % 7, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · simp only [K72]; have := x.isLt; omega
  · simp only [K72]; have := x.isLt; omega
  · simp only [K72]; have := x.isLt; omega

private lemma K72_not_colorable3 : ¬ Colorable3 K72 := by
  rintro ⟨c, hc⟩
  have hcard : ∀ k : Fin 3, (Finset.univ.filter (fun v : Fin 7 => c v = k)).card ≤ 2 := by
    intro k
    apply K72_indep_card_le_two
    intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hc x y hxy (hx.trans hy.symm)
  have hsum : (Finset.univ : Finset (Fin 7)).card =
      ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 7 => c v = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have hle : ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 7 => c v = k)).card ≤
      ∑ _k : Fin 3, 2 := Finset.sum_le_sum fun k _ => hcard k
  simp at hsum hle
  omega

private lemma K72_del_colorable3 :
    ∀ w : Fin 7, ∃ c : Fin 7 → Fin 3,
      ∀ u v, u ≠ w → v ≠ w → K72.Adj u v → c u ≠ c v := by
  intro w
  refine ⟨fun u => ⟨((u.val + 7 - w.val) % 7 - 1) / 2, by omega⟩, ?_⟩
  intro u v hu hv huv hceq
  have huw : u.val ≠ w.val := fun h => hu (Fin.ext h)
  have hvw : v.val ≠ w.val := fun h => hv (Fin.ext h)
  have hval := congrArg Fin.val hceq
  simp only [K72] at huv
  dsimp only at hval
  have := u.isLt; have := v.isLt; have := w.isLt
  omega

private lemma K72_isCore : IsCore K72 :=
  isCore_of_fourCritical K72 K72_not_colorable3 K72_del_colorable3

private lemma K72_bipartite_nhd :
    ∀ u : Fin 7, ∃ c : Fin 7 → Bool, ∀ x y, K72.Adj u x → K72.Adj u y → K72.Adj x y → c x ≠ c y := by
  intro u
  refine ⟨fun v => decide ((v.val + 7 - u.val) % 7 ≤ 3), ?_⟩
  intro x y hux huy hxy heq
  have hiff : ((x.val + 7 - u.val) % 7 ≤ 3) ↔ ((y.val + 7 - u.val) % 7 ≤ 3) := by
    simpa [decide_eq_decide] using heq
  simp only [K72] at hux huy hxy
  have := u.isLt; have := x.isLt; have := y.isLt
  omega

/-! ### Circular clique `K103` (`K_{10/3}` on `Fin 10`) -/

private def K103 : SimpleGraph (Fin 10) where
  Adj u v := 3 ≤ (u.val + 10 - v.val) % 10 ∧ (u.val + 10 - v.val) % 10 ≤ 7
  symm.symm u v h := by have := u.isLt; have := v.isLt; omega
  loopless := ⟨fun u h => by have := u.isLt; omega⟩

private instance : DecidableRel K103.Adj := fun u v => by
  dsimp [K103]; infer_instance

private lemma K103_preconnected : K103.Preconnected := by
  have h0 : ∀ u : Fin 10, K103.Reachable u 0 := by
    intro u
    fin_cases u
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (show K103.Adj 1 4 by decide)).trans
        (SimpleGraph.Adj.reachable (show K103.Adj 4 0 by decide))
    · exact (SimpleGraph.Adj.reachable (show K103.Adj 2 5 by decide)).trans
        (SimpleGraph.Adj.reachable (show K103.Adj 5 0 by decide))
    · exact SimpleGraph.Adj.reachable (show K103.Adj 3 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K103.Adj 4 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K103.Adj 5 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K103.Adj 6 0 by decide)
    · exact SimpleGraph.Adj.reachable (show K103.Adj 7 0 by decide)
    · exact (SimpleGraph.Adj.reachable (show K103.Adj 8 3 by decide)).trans
        (SimpleGraph.Adj.reachable (show K103.Adj 3 0 by decide))
    · exact (SimpleGraph.Adj.reachable (show K103.Adj 9 4 by decide)).trans
        (SimpleGraph.Adj.reachable (show K103.Adj 4 0 by decide))
  intro u v
  exact (h0 u).trans (h0 v).symm

/-- Every independent set in `K103` is contained in three consecutive cyclic vertices `{x, x+1, x+2}`. -/
private lemma K103_indep_subset_triple (S : Finset (Fin 10))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K103.Adj x y) :
    ∃ x : Fin 10, ∀ y ∈ S, (y.val + 10 - x.val) % 10 < 3 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let m2 : Fin 10 := ⟨(a.val + 8) % 10, by omega⟩
    let m1 : Fin 10 := ⟨(a.val + 9) % 10, by omega⟩
    by_cases h2 : m2 ∈ S
    · refine ⟨m2, fun y hy => ?_⟩
      have hya := hind y hy a ha
      have hy2 := hind y hy m2 h2
      simp only [K103, m2] at hya hy2 ⊢
      have := a.isLt; have := y.isLt
      omega
    · by_cases h1 : m1 ∈ S
      · refine ⟨m1, fun y hy => ?_⟩
        have hya := hind y hy a ha
        have hy1 := hind y hy m1 h1
        have hne2 : y.val ≠ (a.val + 8) % 10 := fun h => h2 ((show y = m2 from Fin.ext h) ▸ hy)
        simp only [K103, m1] at hya hy1 ⊢
        have := a.isLt; have := y.isLt
        omega
      · refine ⟨a, fun y hy => ?_⟩
        have hya := hind y hy a ha
        have hne2 : y.val ≠ (a.val + 8) % 10 := fun h => h2 ((show y = m2 from Fin.ext h) ▸ hy)
        have hne1 : y.val ≠ (a.val + 9) % 10 := fun h => h1 ((show y = m1 from Fin.ext h) ▸ hy)
        simp only [K103] at hya
        have := a.isLt; have := y.isLt
        omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

private lemma K103_indep_card_le_three (S : Finset (Fin 10))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K103.Adj x y) : S.card ≤ 3 := by
  obtain ⟨x, hx⟩ := K103_indep_subset_triple S hind
  have hsub : S ⊆ {x, ⟨(x.val + 1) % 10, by omega⟩, ⟨(x.val + 2) % 10, by omega⟩} := by
    intro y hy
    have h := hx y hy
    have := x.isLt; have := y.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : y.val = x.val
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : y.val = (x.val + 1) % 10
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp only; omega)))
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

private lemma K103_triangle_compl (S : Finset (Fin 10))
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ K103.Adj x y) :
    ∃ a b c : Fin 10, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ K103.Adj a b ∧ K103.Adj b c ∧ K103.Adj a c := by
  obtain ⟨x, hx⟩ := K103_indep_subset_triple S hind
  refine ⟨⟨(x.val + 3) % 10, by omega⟩, ⟨(x.val + 6) % 10, by omega⟩,
    ⟨(x.val + 9) % 10, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · intro h; have := hx _ h; dsimp only at this; have := x.isLt; omega
  · simp only [K103]; have := x.isLt; omega
  · simp only [K103]; have := x.isLt; omega
  · simp only [K103]; have := x.isLt; omega

private lemma K103_not_colorable3 : ¬ Colorable3 K103 := by
  rintro ⟨c, hc⟩
  have hcard : ∀ k : Fin 3, (Finset.univ.filter (fun v : Fin 10 => c v = k)).card ≤ 3 := by
    intro k
    apply K103_indep_card_le_three
    intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hc x y hxy (hx.trans hy.symm)
  have hsum : (Finset.univ : Finset (Fin 10)).card =
      ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 10 => c v = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have hle : ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 10 => c v = k)).card ≤
      ∑ _k : Fin 3, 3 := Finset.sum_le_sum fun k _ => hcard k
  simp at hsum hle
  omega

private lemma K103_del_colorable3 :
    ∀ w : Fin 10, ∃ c : Fin 10 → Fin 3,
      ∀ u v, u ≠ w → v ≠ w → K103.Adj u v → c u ≠ c v := by
  intro w
  refine ⟨fun u => ⟨((u.val + 10 - w.val) % 10 - 1) / 3, by omega⟩, ?_⟩
  intro u v hu hv huv hceq
  have huw : u.val ≠ w.val := fun h => hu (Fin.ext h)
  have hvw : v.val ≠ w.val := fun h => hv (Fin.ext h)
  have hval := congrArg Fin.val hceq
  simp only [K103] at huv
  dsimp only at hval
  have := u.isLt; have := v.isLt; have := w.isLt
  omega

private lemma K103_isCore : IsCore K103 :=
  isCore_of_fourCritical K103 K103_not_colorable3 K103_del_colorable3

private lemma K103_bipartite_nhd :
    ∀ u : Fin 10, ∃ c : Fin 10 → Bool,
      ∀ x y, K103.Adj u x → K103.Adj u y → K103.Adj x y → c x ≠ c y := by
  intro u
  refine ⟨fun v => decide ((v.val + 10 - u.val) % 10 ≤ 5), ?_⟩
  intro x y hux huy hxy heq
  have hiff : ((x.val + 10 - u.val) % 10 ≤ 5) ↔ ((y.val + 10 - u.val) % 10 ≤ 5) := by
    simpa [decide_eq_decide] using heq
  simp only [K103] at hux huy hxy
  have := u.isLt; have := x.isLt; have := y.isLt
  omega

/-- No-homomorphism lemma: `K_{7/2}` has no homomorphism to `K_{10/3}` (since `7/2 > 10/3`). -/
private lemma no_hom_K72_K103 : ¬ Nonempty (K72 →g K103) := by
  rintro ⟨f⟩
  let P : Fin 10 → Fin 7 → Prop := fun k v => ((f v).val + 10 - k.val) % 10 < 3
  have hrow : ∀ k : Fin 10, (Finset.univ.filter (fun v : Fin 7 => P k v)).card ≤ 2 := by
    intro k
    apply K72_indep_card_le_two
    intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hx hy
    have hf := f.map_rel hxy
    simp only [K103] at hf
    have := (f x).isLt; have := (f y).isLt; have := k.isLt
    omega
  have hcol : ∀ y : Fin 10,
      (Finset.univ.filter (fun k : Fin 10 => (y.val + 10 - k.val) % 10 < 3)).card = 3 := by
    decide
  have hupper :
      ∑ k : Fin 10, ∑ v : Fin 7, (if P k v then (1 : ℕ) else 0) ≤ 20 := by
    calc
      ∑ k : Fin 10, ∑ v : Fin 7, (if P k v then (1 : ℕ) else 0)
          = ∑ k : Fin 10, (Finset.univ.filter (fun v : Fin 7 => P k v)).card := by
            simp only [Finset.card_filter]
      _ ≤ ∑ _k : Fin 10, 2 := Finset.sum_le_sum fun k _ => hrow k
      _ = 20 := by simp
  have hlower :
      ∑ k : Fin 10, ∑ v : Fin 7, (if P k v then (1 : ℕ) else 0) = 21 := by
    rw [Finset.sum_comm]
    calc
      ∑ v : Fin 7, ∑ k : Fin 10, (if P k v then (1 : ℕ) else 0)
          = ∑ v : Fin 7, (Finset.univ.filter (fun k : Fin 10 => P k v)).card := by
            simp only [Finset.card_filter]
      _ = ∑ _v : Fin 7, 3 := Finset.sum_congr rfl fun v _ => hcol (f v)
      _ = 21 := by simp
  omega

/-! ### The counterexample `G = W7 ⊔ K72` and `H = W5 ⊔ K103` -/

private def G : SimpleGraph (Fin 15) := disjUnion (Wheel 7) K72
private def H : SimpleGraph (Fin 16) := disjUnion (Wheel 5) K103

private lemma isCore_G : IsCore G :=
  isCore_disjUnion
    (wheel_preconnected 7) K72_preconnected
    (wheel_isCore (by omega) (by omega)) K72_isCore
    (no_hom_wheel_of_bipartite_nhd (by omega) (by omega) K72_bipartite_nhd)
    (no_hom_to_wheel_of_triangle_compl (by omega) K72_triangle_compl)

private lemma isCore_H : IsCore H :=
  isCore_disjUnion
    (wheel_preconnected 5) K103_preconnected
    (wheel_isCore (by omega) (by omega)) K103_isCore
    (no_hom_wheel_of_bipartite_nhd (by omega) (by omega) K103_bipartite_nhd)
    (no_hom_to_wheel_of_triangle_compl (by omega) K103_triangle_compl)

private lemma no_hom_G_H : ¬ Nonempty (G →g H) := by
  rintro ⟨f⟩
  rcases nonempty_hom_into_disjUnion K72_preconnected (f.comp (disjInr (Wheel 7) K72)) with h | h
  · exact no_hom_to_wheel_of_triangle_compl (by omega) K72_triangle_compl h
  · exact no_hom_K72_K103 h

private lemma no_hom_H_G : ¬ Nonempty (H →g G) := by
  rintro ⟨f⟩
  rcases nonempty_hom_into_disjUnion (wheel_preconnected 5)
      (f.comp (disjInl (Wheel 5) K103)) with h | h
  · exact no_hom_W5_W7 h
  · exact no_hom_wheel_of_bipartite_nhd (by omega) (by omega) K72_bipartite_nhd h

private lemma directCoprime_G_H : DirectCoprime G H := by
  rintro ⟨a, R, ha, _, ⟨b1, S1, e1, _, _⟩, ⟨b2, S2, e2, _, _⟩⟩
  have h1 : 15 = a * b1 := by
    simpa [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e1
  have h2 : 16 = a * b2 := by
    simpa [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e2
  have hd1 : a ∣ 15 := ⟨b1, h1⟩
  have hd2 : a ∣ 16 := ⟨b2, h2⟩
  have hd : a ∣ 1 := by simpa using Nat.dvd_sub hd2 hd1
  have hle := Nat.le_of_dvd (by decide) hd
  omega

/-- Explicit homomorphism `Wheel 7 →g Wheel 5`. -/
private def hFn : Fin 8 → Fin 6 := ![0, 1, 2, 3, 4, 3, 4, 5]

private lemma hFn_hom : ∀ u v : Fin 8, (Wheel 7).Adj u v → (Wheel 5).Adj (hFn u) (hFn v) := by
  decide

/-- Explicit homomorphism `K103 →g K72`. -/
private def gFn : Fin 10 → Fin 7 := ![0, 0, 1, 2, 2, 3, 4, 4, 5, 6]

private lemma gFn_hom : ∀ u v : Fin 10, K103.Adj u v → K72.Adj (gFn u) (gFn v) := by
  decide

/-- `G × H` is NOT a core: we fold the component `W7 × K103` into `K72 × W5` via `(u, v) ↦ (g v, h u)`
while fixing all other components. -/
private lemma not_isCore_directProduct_G_H : ¬ IsCore (directProduct G H) := by
  intro hcore
  let F : directProduct G H →g directProduct G H :=
    { toFun := fun p =>
        if hu : p.1.val < 8 then
          if hv : p.2.val < 6 then p
          else (⟨8 + (gFn ⟨p.2.val - 6, by omega⟩).val, by omega⟩,
                ⟨(hFn ⟨p.1.val, hu⟩).val, by omega⟩)
        else p
      map_rel' := by
        intro p q hpq
        have hG : G.Adj p.1 q.1 := hpq.1
        have hH : H.Adj p.2 q.2 := hpq.2
        have hu_iff : p.1.val < 8 ↔ q.1.val < 8 := disjUnion_adj_lt_iff hG
        have hv_iff : p.2.val < 6 ↔ q.2.val < 6 := disjUnion_adj_lt_iff hH
        by_cases hu : p.1.val < 8
        · have huq : q.1.val < 8 := hu_iff.mp hu
          by_cases hv : p.2.val < 6
          · have hvq : q.2.val < 6 := hv_iff.mp hv
            simp only [hu, hv, huq, hvq, ↓reduceDIte]
            exact hpq
          · have hvq : ¬ q.2.val < 6 := fun h => hv (hv_iff.mpr h)
            simp only [hu, hv, huq, hvq, ↓reduceDIte]
            have hW7 : (Wheel 7).Adj ⟨p.1.val, hu⟩ ⟨q.1.val, huq⟩ :=
              (disjUnion_adj_left hu huq).mp hG
            have hK103 : K103.Adj ⟨p.2.val - 6, by omega⟩ ⟨q.2.val - 6, by omega⟩ :=
              (disjUnion_adj_right hv hvq).mp hH
            have hW5 := hFn_hom _ _ hW7
            have hK72 := gFn_hom _ _ hK103
            constructor
            · have h1 : ¬ (8 + (gFn ⟨p.2.val - 6, by omega⟩).val < 8) := by omega
              have h2 : ¬ (8 + (gFn ⟨q.2.val - 6, by omega⟩).val < 8) := by omega
              refine (disjUnion_adj_right h1 h2).mpr ?_
              convert hK72 using 1 <;> apply Fin.ext <;> dsimp <;> omega
            · have h1 : (hFn ⟨p.1.val, hu⟩).val < 6 := (hFn ⟨p.1.val, hu⟩).isLt
              have h2 : (hFn ⟨q.1.val, huq⟩).val < 6 := (hFn ⟨q.1.val, huq⟩).isLt
              exact (disjUnion_adj_left h1 h2).mpr hW5
        · have huq : ¬ q.1.val < 8 := fun h => hu (hu_iff.mpr h)
          simp only [hu, huq, ↓reduceDIte]
          exact hpq }
  have hinj := hcore F
  have heq : F (⟨0, by omega⟩, ⟨6, by omega⟩) = F (⟨8, by omega⟩, ⟨0, by omega⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> decide
  have hneq : ((⟨0, by omega⟩ : Fin 15), (⟨6, by omega⟩ : Fin 16)) ≠
      ((⟨8, by omega⟩ : Fin 15), (⟨0, by omega⟩ : Fin 16)) := by
    decide
  exact hneq (hinj heq)

theorem disproof_main : ¬ (type_of% @OMA.S_mo_203291.main) := by
  intro hmain
  exact not_isCore_directProduct_G_H
    (hmain 15 16 G H isCore_G isCore_H no_hom_G_H no_hom_H_G directCoprime_G_H)

end OMA.P_mo_203291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203291.main) :=
  OMA.P_mo_203291.disproof_main
