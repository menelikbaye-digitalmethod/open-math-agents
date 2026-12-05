import OMAStatements.S_wp_complete_graph
import Mathlib

-- Problem wp-complete-graph: Gurvich's Δ-conjecture. Proof after Liu and Tang (arXiv:2608.08799):
-- merge the colours down to three, then induct on the number of vertices.

namespace OMA.P_wp_complete_graph
open OMA.S_wp_complete_graph
open Classical

variable {V : Type}

def Stab (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R u v

def MS (R : V → V → Prop) (A S : Finset V) : Prop :=
  S ⊆ A ∧ Stab R S ∧ ∀ x ∈ A, x ∉ S → ∃ y ∈ S, y ≠ x ∧ R x y

theorem MS.congr {R R' : V → V → Prop} (h : ∀ u v, R u v ↔ R' u v) {A S : Finset V}
    (m : MS R A S) : MS R' A S := by
  refine ⟨m.1, ?_, ?_⟩
  · intro u hu v hv huv hr
    exact m.2.1 u hu v hv huv ((h u v).mpr hr)
  · intro x hx hxS
    obtain ⟨y, hy, hyx, hr⟩ := m.2.2 x hx hxS
    exact ⟨y, hy, hyx, (h x y).mp hr⟩

theorem ext_ms (R : V → V → Prop) (hsym : ∀ u v, R u v → R v u) (A S : Finset V)
    (hSA : S ⊆ A) (hS : Stab R S) : ∃ T : Finset V, S ⊆ T ∧ MS R A T := by
  have hne : (A.powerset.filter (fun T => S ⊆ T ∧ Stab R T)).Nonempty := by
    refine ⟨S, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hSA, Finset.Subset.refl S, hS⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTA, hST, hTs⟩ := hT
  refine ⟨T, hST, hTA, hTs, ?_⟩
  intro x hxA hxT
  by_contra hcon
  have hno : ∀ y ∈ T, y ≠ x → ¬ R x y := by
    intro y hy hyx hR
    exact hcon ⟨y, hy, hyx, hR⟩
  have hins : insert x T ∈ A.powerset.filter (fun T => S ⊆ T ∧ Stab R T) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hxA hTA, hST.trans (Finset.subset_insert x T), ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_insert] at hu hv
    rcases hu with hu | hu
    · rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu]
        exact hno v hv (fun h => huv (hu.trans h.symm))
    · rcases hv with hv | hv
      · rw [hv]
        intro h
        exact hno u hu (fun h' => huv (h'.trans hv.symm)) (hsym _ _ h)
      · exact hTs u hu v hv huv
  have h1 := hmax _ hins
  rw [Finset.card_insert_of_notMem hxT] at h1
  omega

def Concl {K : Type} (col : V → V → K) (A : Finset V) (k1 k2 k3 : K) : Prop :=
  ∃ I1 I2 I3 : Finset V, MS (fun u v => col u v = k1) A I1 ∧ MS (fun u v => col u v = k2) A I2 ∧
    MS (fun u v => col u v = k3) A I3 ∧ ∀ v, v ∈ I1 → v ∈ I2 → v ∈ I3 → False

theorem Concl.swap12 {K : Type} {col : V → V → K} {A : Finset V} {k1 k2 k3 : K}
    (h : Concl col A k1 k2 k3) : Concl col A k2 k1 k3 := by
  obtain ⟨I1, I2, I3, h1, h2, h3, h⟩ := h
  exact ⟨I2, I1, I3, h2, h1, h3, fun v a b c => h v b a c⟩

theorem Concl.swap23 {K : Type} {col : V → V → K} {A : Finset V} {k1 k2 k3 : K}
    (h : Concl col A k1 k2 k3) : Concl col A k1 k3 k2 := by
  obtain ⟨I1, I2, I3, h1, h2, h3, h⟩ := h
  exact ⟨I1, I3, I2, h1, h3, h2, fun v a b c => h v a c b⟩

theorem Concl.swap13 {K : Type} {col : V → V → K} {A : Finset V} {k1 k2 k3 : K}
    (h : Concl col A k1 k2 k3) : Concl col A k3 k2 k1 := by
  obtain ⟨I1, I2, I3, h1, h2, h3, h⟩ := h
  exact ⟨I3, I2, I1, h3, h2, h1, fun v a b c => h v c b a⟩

/-- Delete the `k2`-neighbours of `x`, solve the smaller instance, lift back. -/
theorem step {K : Type} (col : V → V → K) (hsym : ∀ u v, col u v = col v u)
    (A : Finset V) (k1 k2 k3 : K)
    (IH : ∀ B : Finset V, B.card < A.card →
      (∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        col a b = k1 ∧ col b c = k2 ∧ col c a = k3) →
      Concl col B k1 k2 k3)
    (x p q v : V) (hx : x ∈ A) (hp : p ∈ A) (hq : q ∈ A) (hv : v ∈ A)
    (hxp : x ≠ p) (hpq : p ≠ q) (hqx : q ≠ x) (hvx : v ≠ x)
    (c1 : col x p = k1) (c2 : col p q = k2) (c3 : col q x = k3) (cv : col x v = k2)
    (h12 : k1 ≠ k2) (h23 : k2 ≠ k3) :
    Concl col A k1 k2 k3 := by
  obtain ⟨B, memB⟩ : ∃ B : Finset V, ∀ u, u ∈ B ↔ u ∈ A ∧ (u = x ∨ col x u ≠ k2) :=
    ⟨A.filter (fun u => u = x ∨ col x u ≠ k2), fun u => Finset.mem_filter⟩
  have hBA : B ⊆ A := fun u hu => ((memB u).mp hu).1
  have hvB : v ∉ B := by
    intro h
    rcases ((memB v).mp h).2 with h | h
    · exact hvx h
    · exact h cv
  have hcard : B.card < A.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hBA, ?_⟩
    intro h
    apply hvB
    rw [h]
    exact hv
  have hxB : x ∈ B := (memB x).mpr ⟨hx, Or.inl rfl⟩
  have hpB : p ∈ B := (memB p).mpr ⟨hp, Or.inr (by rw [c1]; exact h12)⟩
  have hqB : q ∈ B := (memB q).mpr ⟨hq, Or.inr (by rw [hsym x q, c3]; exact Ne.symm h23)⟩
  obtain ⟨I1, I2, I3, m1, m2, m3, hemp⟩ :=
    IH B hcard ⟨x, hxB, p, hpB, q, hqB, hxp, hpq, hqx, c1, c2, c3⟩
  obtain ⟨T1, hI1T1, n1⟩ := ext_ms (fun u v => col u v = k1)
    (fun u v h => (hsym v u).trans h) A I1 (m1.1.trans hBA) m1.2.1
  obtain ⟨T3, hI3T3, n3⟩ := ext_ms (fun u v => col u v = k3)
    (fun u v h => (hsym v u).trans h) A I3 (m3.1.trans hBA) m3.2.1
  have hxI2 : x ∈ I2 := by
    by_contra hx2
    obtain ⟨y, hy, hyx, hc⟩ := m2.2.2 x hxB hx2
    rcases ((memB y).mp (m2.1 hy)).2 with h | h
    · exact hyx h
    · exact h hc
  have key : ∀ (k : K) (I T : Finset V), MS (fun u v => col u v = k) B I → I ⊆ T →
      MS (fun u v => col u v = k) A T → ∀ w, w ∈ T → w ∈ B → w ∈ I := by
    intro k I T mI hIT mT w hwT hwB
    by_contra hwI
    obtain ⟨y, hy, hyw, hc⟩ := mI.2.2 w hwB hwI
    exact mT.2.1 w hwT y (hIT hy) (Ne.symm hyw) hc
  refine ⟨T1, I2, T3, n1, ⟨m2.1.trans hBA, m2.2.1, ?_⟩, n3, ?_⟩
  · intro u huA hu2
    by_cases huB : u ∈ B
    · exact m2.2.2 u huB hu2
    · have hnot : ¬ (u = x ∨ col x u ≠ k2) := fun h => huB ((memB u).mpr ⟨huA, h⟩)
      have hux : u ≠ x := fun h => hnot (Or.inl h)
      have hcu : col x u = k2 := by
        by_contra h
        exact hnot (Or.inr h)
      exact ⟨x, hxI2, Ne.symm hux, (hsym u x).trans hcu⟩
  · intro w h1 h2 h3
    have hwB := m2.1 h2
    exact hemp w (key k1 I1 T1 m1 hI1T1 n1 w h1 hwB) h2 (key k3 I3 T3 m3 hI3T3 n3 w h3 hwB)

theorem stab_pair {K : Type} (col : V → V → K) (hsym : ∀ u v, col u v = col v u) (k : K)
    (p q : V) (h : col p q ≠ k) : Stab (fun u v => col u v = k) ({p, q} : Finset V) := by
  intro u hu v hv huv
  rw [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu
  · rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · rw [hu, hv]; exact h
  · rcases hv with hv | hv
    · rw [hu, hv]
      intro hh
      exact h ((hsym p q).trans hh)
    · exact absurd (hu.trans hv.symm) huv

theorem pair_sub {A : Finset V} {p q : V} (hp : p ∈ A) (hq : q ∈ A) :
    ({p, q} : Finset V) ⊆ A :=
  Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)

theorem mem_l (p q : V) : p ∈ ({p, q} : Finset V) := Finset.mem_insert_self p {q}

theorem mem_r (p q : V) : q ∈ ({p, q} : Finset V) :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self q)

theorem probe {K : Type} (col : V → V → K) (hsym : ∀ u v, col u v = col v u)
    (A : Finset V) (k1 k2 k3 : K) (S1 S2 S3 : Finset V)
    (h1 : S1 ⊆ A) (h2 : S2 ⊆ A) (h3 : S3 ⊆ A)
    (s1 : Stab (fun u v => col u v = k1) S1) (s2 : Stab (fun u v => col u v = k2) S2)
    (s3 : Stab (fun u v => col u v = k3) S3) :
    Concl col A k1 k2 k3 ∨ ∃ x ∈ A, (∀ u ∈ S1, u ≠ x → col x u ≠ k1) ∧
      (∀ u ∈ S2, u ≠ x → col x u ≠ k2) ∧ (∀ u ∈ S3, u ≠ x → col x u ≠ k3) := by
  obtain ⟨T1, a1, n1⟩ := ext_ms (fun u v => col u v = k1)
    (fun u v h => (hsym v u).trans h) A S1 h1 s1
  obtain ⟨T2, a2, n2⟩ := ext_ms (fun u v => col u v = k2)
    (fun u v h => (hsym v u).trans h) A S2 h2 s2
  obtain ⟨T3, a3, n3⟩ := ext_ms (fun u v => col u v = k3)
    (fun u v h => (hsym v u).trans h) A S3 h3 s3
  by_cases he : ∃ x, x ∈ T1 ∧ x ∈ T2 ∧ x ∈ T3
  · obtain ⟨x, x1, x2, x3⟩ := he
    right
    refine ⟨x, n1.1 x1, ?_, ?_, ?_⟩
    · intro u hu hux
      exact n1.2.1 x x1 u (a1 hu) (Ne.symm hux)
    · intro u hu hux
      exact n2.2.1 x x2 u (a2 hu) (Ne.symm hux)
    · intro u hu hux
      exact n3.2.1 x x3 u (a3 hu) (Ne.symm hux)
  · left
    exact ⟨T1, T2, T3, n1, n2, n3, fun v a b c => he ⟨v, a, b, c⟩⟩

theorem core {K : Type} (col : V → V → K) (hsym : ∀ u v, col u v = col v u) :
    ∀ n : ℕ, ∀ (A : Finset V) (k1 k2 k3 : K), A.card = n →
      k1 ≠ k2 → k2 ≠ k3 → k3 ≠ k1 →
      (∀ u v, col u v = k1 ∨ col u v = k2 ∨ col u v = k3) →
      (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        col a b = k1 ∧ col b c = k2 ∧ col c a = k3) →
      Concl col A k1 k2 k3 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  intro A k1 k2 k3 hn h12 h23 h31 hcov htri
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hca, cab, cbc, cca⟩ := htri
  have sym' : ∀ (k : K) (u v : V), col u v = k → col v u = k :=
    fun k u v h => (hsym v u).trans h
  have cba : col b a = k1 := sym' _ _ _ cab
  have ccb : col c b = k2 := sym' _ _ _ cbc
  have cac : col a c = k3 := sym' _ _ _ cca
  rcases probe col hsym A k1 k2 k3 {b, c} {c, a} {a, b}
      (pair_sub hb hc) (pair_sub hc ha) (pair_sub ha hb)
      (stab_pair col hsym k1 b c (by rw [cbc]; exact Ne.symm h12))
      (stab_pair col hsym k2 c a (by rw [cca]; exact Ne.symm h23))
      (stab_pair col hsym k3 a b (by rw [cab]; exact Ne.symm h31)) with
    hdone | ⟨x, hxA, x1, x2, x3⟩
  · exact hdone
  have hxa : x ≠ a := by
    intro h
    apply x1 b (mem_l b c) (fun h' => hab (h.symm.trans h'.symm))
    rw [h]; exact cab
  have hxb : x ≠ b := by
    intro h
    apply x2 c (mem_l c a) (fun h' => hbc (h.symm.trans h'.symm))
    rw [h]; exact cbc
  have hxc : x ≠ c := by
    intro h
    apply x3 a (mem_l a b) (fun h' => hca (h.symm.trans h'.symm))
    rw [h]; exact cca
  have cxb : col x b = k2 := by
    rcases hcov x b with h | h | h
    · exact absurd h (x1 b (mem_l b c) (Ne.symm hxb))
    · exact h
    · exact absurd h (x3 b (mem_r a b) (Ne.symm hxb))
  have cxc : col x c = k3 := by
    rcases hcov x c with h | h | h
    · exact absurd h (x1 c (mem_r b c) (Ne.symm hxc))
    · exact absurd h (x2 c (mem_l c a) (Ne.symm hxc))
    · exact h
  have cxa : col x a = k1 := by
    rcases hcov x a with h | h | h
    · exact h
    · exact absurd h (x2 a (mem_r c a) (Ne.symm hxa))
    · exact absurd h (x3 a (mem_l a b) (Ne.symm hxa))
  rcases probe col hsym A k1 k2 k3 {a, c} {a, b} {b, c}
      (pair_sub ha hc) (pair_sub ha hb) (pair_sub hb hc)
      (stab_pair col hsym k1 a c (by rw [cac]; exact h31))
      (stab_pair col hsym k2 a b (by rw [cab]; exact h12))
      (stab_pair col hsym k3 b c (by rw [cbc]; exact h23)) with
    hdone | ⟨y, hyA, y1, y2, y3⟩
  · exact hdone
  have hya : y ≠ a := by
    intro h
    apply y3 c (mem_r b c) (fun h' => hca (h'.trans h))
    rw [h]; exact cac
  have hyb : y ≠ b := by
    intro h
    apply y1 a (mem_l a c) (fun h' => hab (h'.trans h))
    rw [h]; exact cba
  have hyc : y ≠ c := by
    intro h
    apply y2 b (mem_r a b) (fun h' => hbc (h'.trans h))
    rw [h]; exact ccb
  have cya : col y a = k3 := by
    rcases hcov y a with h | h | h
    · exact absurd h (y1 a (mem_l a c) (Ne.symm hya))
    · exact absurd h (y2 a (mem_l a b) (Ne.symm hya))
    · exact h
  have cyb : col y b = k1 := by
    rcases hcov y b with h | h | h
    · exact h
    · exact absurd h (y2 b (mem_r a b) (Ne.symm hyb))
    · exact absurd h (y3 b (mem_l b c) (Ne.symm hyb))
  have cyc : col y c = k2 := by
    rcases hcov y c with h | h | h
    · exact absurd h (y1 c (mem_r a c) (Ne.symm hyc))
    · exact h
    · exact absurd h (y3 c (mem_r b c) (Ne.symm hyc))
  have hxy : x ≠ y := by
    intro h
    rw [h] at cxa
    exact h31 (cya.symm.trans cxa)
  rcases hcov x y with h | h | h
  · -- colour k1: triangle x, c, y; delete the k2-neighbours of x (b goes)
    apply Concl.swap13
    refine step col hsym A k3 k2 k1 ?_ x c y b hxA hc hyA hb hxc (Ne.symm hyc) (Ne.symm hxy)
      (Ne.symm hxb) cxc (sym' _ _ _ cyc) (sym' _ _ _ h) cxb (Ne.symm h23) (Ne.symm h12)
    intro B hB ht
    exact ih B.card (by omega) B k3 k2 k1 rfl (Ne.symm h23) (Ne.symm h12) (Ne.symm h31)
      (fun u v => by have := hcov u v; tauto) ht
  · -- colour k2: triangle x, a, y; delete the k3-neighbours of x (c goes)
    apply Concl.swap23
    refine step col hsym A k1 k3 k2 ?_ x a y c hxA ha hyA hc hxa (Ne.symm hya) (Ne.symm hxy)
      (Ne.symm hxc) cxa (sym' _ _ _ cya) (sym' _ _ _ h) cxc (Ne.symm h31) (Ne.symm h23)
    intro B hB ht
    exact ih B.card (by omega) B k1 k3 k2 rfl (Ne.symm h31) (Ne.symm h23) (Ne.symm h12)
      (fun u v => by have := hcov u v; tauto) ht
  · -- colour k3: triangle x, b, y; delete the k1-neighbours of x (a goes)
    apply Concl.swap12
    refine step col hsym A k2 k1 k3 ?_ x b y a hxA hb hyA ha hxb (Ne.symm hyb) (Ne.symm hxy)
      (Ne.symm hxa) cxb (sym' _ _ _ cyb) (sym' _ _ _ h) cxa (Ne.symm h12) (Ne.symm h31)
    intro B hB ht
    exact ih B.card (by omega) B k2 k1 k3 rfl (Ne.symm h12) (Ne.symm h31) (Ne.symm h23)
      (fun u v => by have := hcov u v; tauto) ht

/-- Merge all colours other than `k1`, `k2` into one. -/
noncomputable def mcol {d : ℕ} (c : Sym2 V → Fin d) (k1 k2 : Fin d) (u v : V) : Fin 3 :=
  if c s(u, v) = k1 then 0 else if c s(u, v) = k2 then 1 else 2

theorem mcol_sym {d : ℕ} (c : Sym2 V → Fin d) (k1 k2 : Fin d) (u v : V) :
    mcol c k1 k2 u v = mcol c k1 k2 v u := by
  unfold mcol
  rw [Sym2.eq_swap]

theorem mcol0 {d : ℕ} (c : Sym2 V → Fin d) (k1 k2 : Fin d) (u v : V) :
    mcol c k1 k2 u v = 0 ↔ c s(u, v) = k1 := by
  have e1 : (1 : Fin 3) ≠ 0 := by decide
  have e2 : (2 : Fin 3) ≠ 0 := by decide
  unfold mcol
  by_cases h1 : c s(u, v) = k1
  · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : c s(u, v) = k2
    · rw [if_pos h2]; exact ⟨fun h => absurd h e1, fun h => absurd h h1⟩
    · rw [if_neg h2]; exact ⟨fun h => absurd h e2, fun h => absurd h h1⟩

theorem mcol1 {d : ℕ} (c : Sym2 V → Fin d) (k1 k2 : Fin d) (h12 : k1 ≠ k2) (u v : V) :
    mcol c k1 k2 u v = 1 ↔ c s(u, v) = k2 := by
  have e1 : (0 : Fin 3) ≠ 1 := by decide
  have e2 : (2 : Fin 3) ≠ 1 := by decide
  unfold mcol
  by_cases h1 : c s(u, v) = k1
  · rw [if_pos h1]
    exact ⟨fun h => absurd h e1, fun h => absurd (h1.symm.trans h) h12⟩
  · rw [if_neg h1]
    by_cases h2 : c s(u, v) = k2
    · rw [if_pos h2]; exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [if_neg h2]; exact ⟨fun h => absurd h e2, fun h => absurd h h2⟩

theorem mcol2 {d : ℕ} (c : Sym2 V → Fin d) (k1 k2 : Fin d) (u v : V) :
    mcol c k1 k2 u v = 2 ↔ c s(u, v) ≠ k1 ∧ c s(u, v) ≠ k2 := by
  have e1 : (0 : Fin 3) ≠ 2 := by decide
  have e2 : (1 : Fin 3) ≠ 2 := by decide
  unfold mcol
  by_cases h1 : c s(u, v) = k1
  · rw [if_pos h1]
    exact ⟨fun h => absurd h e1, fun h => absurd h1 h.1⟩
  · rw [if_neg h1]
    by_cases h2 : c s(u, v) = k2
    · rw [if_pos h2]; exact ⟨fun h => absurd h e2, fun h => absurd h2 h.2⟩
    · rw [if_neg h2]; exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩

theorem bridge [Fintype V] {d : ℕ} (c : Sym2 V → Fin d) (i : Fin d) (T : Finset V)
    (m : MS (fun u v => c s(u, v) = i) Finset.univ T) :
    IsMaxIndep (comp c i) (↑T : Set V) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv hadj
    unfold comp at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact m.2.1 u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hadj.1 h
    · refine m.2.1 u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hadj.1 ?_
      show c s(u, v) = i
      rw [Sym2.eq_swap]
      exact h
  · intro x hx
    obtain ⟨y, hy, hyx, hc⟩ :=
      m.2.2 x (Finset.mem_univ x) (fun h => hx (Finset.mem_coe.mpr h))
    refine ⟨y, Finset.mem_coe.mpr hy, ?_⟩
    unfold comp
    rw [SimpleGraph.fromRel_adj]
    exact ⟨Ne.symm hyx, Or.inl hc⟩

theorem final [Fintype V] {d : ℕ} (c : Sym2 V → Fin d) (a b e : V) (k1 k2 k3 : Fin d)
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e)
    (hk1 : c s(a, b) = k1) (hk2 : c s(b, e) = k2) (hk3 : c s(a, e) = k3)
    (h12 : k1 ≠ k2) (h23 : k2 ≠ k3) (h13 : k1 ≠ k3) :
    ∃ S : Fin d → Set V, (∀ i, IsMaxIndep (comp c i) (S i)) ∧ (⋂ i, S i) = ∅ := by
  have cov : ∀ u v, mcol c k1 k2 u v = 0 ∨ mcol c k1 k2 u v = 1 ∨ mcol c k1 k2 u v = 2 := by
    intro u v
    have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    exact h3 _
  have hea : mcol c k1 k2 e a = 2 := by
    rw [mcol2, Sym2.eq_swap, hk3]
    exact ⟨Ne.symm h13, Ne.symm h23⟩
  obtain ⟨I1, I2, I3, m1, m2, m3, hemp⟩ :=
    core (mcol c k1 k2) (mcol_sym c k1 k2) (Finset.univ : Finset V).card Finset.univ 0 1 2 rfl
      (by decide) (by decide) (by decide) cov
      ⟨a, Finset.mem_univ a, b, Finset.mem_univ b, e, Finset.mem_univ e, hab, hbe, Ne.symm hae,
        (mcol0 c k1 k2 a b).mpr hk1, (mcol1 c k1 k2 h12 b e).mpr hk2, hea⟩
  have hsymc : ∀ i : Fin d, ∀ u v : V, c s(u, v) = i → c s(v, u) = i := by
    intro i u v h
    rw [Sym2.eq_swap]
    exact h
  have hex : ∀ i : Fin d, ∃ T : Finset V, MS (fun u v => c s(u, v) = i) Finset.univ T ∧
      (i = k1 → T = I1) ∧ (i = k2 → T = I2) ∧ (i ≠ k1 → i ≠ k2 → I3 ⊆ T) := by
    intro i
    by_cases hi1 : i = k1
    · refine ⟨I1, ?_, fun _ => rfl, fun h => absurd (hi1.symm.trans h) h12,
        fun h => absurd hi1 h⟩
      rw [hi1]
      exact m1.congr (fun u v => mcol0 c k1 k2 u v)
    · by_cases hi2 : i = k2
      · refine ⟨I2, ?_, fun h => absurd h hi1, fun _ => rfl, fun _ h => absurd hi2 h⟩
        rw [hi2]
        exact m2.congr (fun u v => mcol1 c k1 k2 h12 u v)
      · have hst : Stab (fun u v => c s(u, v) = i) I3 := by
          intro u hu v hv huv hci
          apply m3.2.1 u hu v hv huv
          show mcol c k1 k2 u v = 2
          rw [mcol2, hci]
          exact ⟨hi1, hi2⟩
        obtain ⟨T, hIT, mT⟩ := ext_ms (fun u v => c s(u, v) = i) (hsymc i) Finset.univ I3
          (Finset.subset_univ I3) hst
        exact ⟨T, mT, fun h => absurd h hi1, fun h => absurd h hi2, fun _ _ => hIT⟩
  choose T hT using hex
  refine ⟨fun i => (↑(T i) : Set V), fun i => bridge c i (T i) (hT i).1, ?_⟩
  ext v
  constructor
  · intro hv
    rw [Set.mem_iInter] at hv
    have v1 : v ∈ I1 := by
      have h : v ∈ (↑(T k1) : Set V) := hv k1
      rw [(hT k1).2.1 rfl] at h
      exact Finset.mem_coe.mp h
    have v2 : v ∈ I2 := by
      have h : v ∈ (↑(T k2) : Set V) := hv k2
      rw [(hT k2).2.2.1 rfl] at h
      exact Finset.mem_coe.mp h
    exfalso
    by_cases v3 : v ∈ I3
    · exact hemp v v1 v2 v3
    · obtain ⟨y, hy, hyv, hcy⟩ := m3.2.2 v (Finset.mem_univ v) v3
      have hne := (mcol2 c k1 k2 v y).mp hcy
      have hTj := hT (c s(v, y))
      have hy' : y ∈ T (c s(v, y)) := hTj.2.2.2 hne.1 hne.2 hy
      have hvj : v ∈ (↑(T (c s(v, y))) : Set V) := hv _
      exact hTj.1.2.1 v (Finset.mem_coe.mp hvj) y hy' (Ne.symm hyv) rfl
  · intro h
    exact ((Set.mem_empty_iff_false v).mp h).elim

end OMA.P_wp_complete_graph

theorem OMA.solution : type_of% @OMA.S_wp_complete_graph.main := by
  intro V _ d c h
  obtain ⟨a, b, e, hab, hbe, hae, h1, h2, h3⟩ := h
  exact OMA.P_wp_complete_graph.final c a b e _ _ _ hab hbe hae rfl rfl rfl h1 h2 h3
