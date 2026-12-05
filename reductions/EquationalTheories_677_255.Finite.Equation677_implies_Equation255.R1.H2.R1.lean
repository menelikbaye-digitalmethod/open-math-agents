import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

/-!
Fiber-structure reduction of R1.H2 (lifting E255 along a proper nontrivial congruence).

We prove four unconditional structural results for any finite E677 magma G with a proper
nontrivial congruence r whose quotient satisfies E255:
1. Every congruence class of r has the exact same cardinality m >= 2 (via three applications
   of fibre_transport to the E677 identity).
2. For each x in G, left translation restricts the fixer class [(x ◇ x) ◇ x]_r injectively
   into the symmetric group of the fiber [x]_r.
3. Unconditional resolution of m = 2: when the common fiber size is 2, |A| = 2 = |Sym(2)|
   forces some fixer-class element to act as the identity on [x]_r, proving E255.
4. Fiber-size obstructions: when m = 3, every congruence class contains at least one element
   satisfying E255 (since Sym(3) has only 2 derangements), resolving the fiber-homogeneous
   case; and whenever G/r contains an idempotent e, its fiber [e]_r is an E677 submagma,
   ruling out m in {2, 3, 4} via kernel-checked nonexistence of E677 magmas of orders 2, 3, 4.

These eliminate m = 2 completely, fiber-homogeneous m = 3 completely, and m in {2, 3, 4} for
all idempotent-quotient extensions, splitting R1.H2 into three strictly narrower hypotheses:
H1 (idempotent-free quotient, m = 3, per-class E255 witness, non-homogeneous fibers),
H2 (idempotent-free quotient, m >= 4), and H3 (idempotent quotient, m >= 5).

Credit: @steph4n-gh
-/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R1

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

private lemma class_card_left_mul {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) (y a : G) :
    Nat.card {x : G // r.r x a} = Nat.card {z : G // r.r z (y ◇ a)} :=
  Nat.card_congr (Equiv.ofBijective _ (fibre_transport h r hc y a))

/-- Every congruence class of a congruence on a finite E677 magma has the same cardinality. -/
private lemma class_card_eq {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) (a b : G) :
    Nat.card {x : G // r.r x a} = Nat.card {x : G // r.r x b} := by
  have h0 : Nat.card {x : G // r.r x a} =
      Nat.card {x : G // r.r x (b ◇ (a ◇ ((b ◇ a) ◇ b)))} := by
    rw [← h a b]
  have h1 := (class_card_left_mul h r hc b (a ◇ ((b ◇ a) ◇ b))).symm
  have h2 := (class_card_left_mul h r hc a ((b ◇ a) ◇ b)).symm
  have h3 := (class_card_left_mul h r hc (b ◇ a) b).symm
  exact h0.trans (h1.trans (h2.trans h3))

/-- A non-equality congruence on a finite E677 magma has class cardinality at least 2. -/
private lemma two_le_class_card {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hne : r ≠ ⊥) (a : G) :
    2 ≤ Nat.card {x : G // r.r x a} := by
  have hex : ∃ u v : G, r.r u v ∧ u ≠ v := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    constructor
    · intro huv
      exact hno u v huv
    · intro huv
      rw [huv]
  obtain ⟨u, v, huv, hne_uv⟩ := hex
  rw [class_card_eq h r hc a v]
  have hcard : 1 < Nat.card {x : G // r.r x v} := by
    let _ : Fintype {x : G // r.r x v} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨u, huv⟩, ⟨v, r.refl v⟩, fun heq => hne_uv (congrArg Subtype.val heq)⟩
  omega

/-- If G/r satisfies E255, left translation by any element of [(x ◇ x) ◇ x]_r preserves [x]_r
and injects [(x ◇ x) ◇ x]_r into the permutations of [x]_r. -/
private lemma fixer_preserves_class {G : Type} [Magma G]
    (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    {x p v : G} (hp : r.r p ((x ◇ x) ◇ x)) (hv : r.r v x) :
    r.r (p ◇ v) x :=
  r.trans (hc p v ((x ◇ x) ◇ x) x hp hv) (r.symm (hq x))

private lemma fiber_perm_injective {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    {x p q : G} (_hp : r.r p ((x ◇ x) ◇ x)) (hq' : r.r q ((x ◇ x) ◇ x))
    (heq : ∀ v : G, r.r v x → p ◇ v = q ◇ v) : p = q := by
  have hqx : r.r (q ◇ x) x := fixer_preserves_class r hc hq hq' (r.refl x)
  have hv : r.r (x ◇ ((q ◇ x) ◇ q)) x := by
    have hinv := hc _ _ _ _ hqx
      (hc _ _ _ _ (hc _ _ _ _ (r.refl q) hqx) (r.refl q))
    rw [inverse_left h q x] at hinv
    exact r.symm hinv
  have h1 : p ◇ x = q ◇ x := heq x (r.refl x)
  have h2 : p ◇ (x ◇ ((q ◇ x) ◇ q)) = p ◇ (x ◇ ((p ◇ x) ◇ p)) := by
    calc p ◇ (x ◇ ((q ◇ x) ◇ q))
        = q ◇ (x ◇ ((q ◇ x) ◇ q)) := heq _ hv
      _ = x := (h x q).symm
      _ = p ◇ (x ◇ ((p ◇ x) ◇ p)) := h x p
  have h3 : (q ◇ x) ◇ q = (p ◇ x) ◇ p :=
    left_injective h x (left_injective h p h2)
  rw [h1] at h3
  exact (left_injective h (q ◇ x) h3).symm

/-- Unconditional E255 when every congruence class has cardinality 2. -/
private lemma e255_of_fiber_card_two {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (hcard : ∀ a : G, Nat.card {x : G // r.r x a} = 2) :
    Equation255 G := by
  intro x
  classical
  let C := {v : G // r.r v x}
  let A := {p : G // r.r p ((x ◇ x) ◇ x)}
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype A := Fintype.ofFinite A
  have hcC : Fintype.card C = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard x
  have hcA : Fintype.card A = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard ((x ◇ x) ◇ x)
  let act : A → Equiv.Perm C := fun p =>
    Equiv.ofBijective
      (fun v : C => (⟨p.val ◇ v.val, fixer_preserves_class r hc hq p.property v.property⟩ : C))
      (by
        refine (Finite.injective_iff_surjective).mp ?_ |> fun hsurj => ⟨?_, hsurj⟩
        · intro u v huv
          exact Subtype.ext (left_injective h p.val (congrArg Subtype.val huv))
        · intro u v huv
          exact Subtype.ext (left_injective h p.val (congrArg Subtype.val huv)))
  have hinj : Function.Injective act := by
    intro p q hpq
    apply Subtype.ext
    apply fiber_perm_injective h r hc hq p.property q.property
    intro v hv
    have hval := congrArg (fun e : Equiv.Perm C => (e ⟨v, hv⟩).val) hpq
    exact hval
  have hcardP : Fintype.card (Equiv.Perm C) = 2 := by
    rw [Fintype.card_perm, hcC]
    decide
  have hsurj : Function.Surjective act := by
    have heqcard : Fintype.card A = Fintype.card (Equiv.Perm C) := hcA.trans hcardP.symm
    exact (Fintype.bijective_iff_injective_and_card act).mpr ⟨hinj, heqcard⟩ |>.2
  obtain ⟨p, hp⟩ := hsurj (Equiv.refl C)
  have hfix : p.val ◇ x = x := by
    have hval := congrArg (fun e : Equiv.Perm C => (e ⟨x, r.refl x⟩).val) hp
    exact hval
  have hp_eq : p.val = (x ◇ x) ◇ x := diagonal_preimage h hfix
  rw [hp_eq] at hfix
  exact hfix.symm

/-- Every congruence class of size 3 contains at least one element satisfying E255. -/
private lemma fin3_perm_has_fixed_aux :
    let perms3 : List (Nat × Nat × Nat) :=
      [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    let hasFix (p : Nat × Nat × Nat) : Bool := p.1 == 0 || p.2.1 == 1 || p.2.2 == 2
    perms3.all (fun a =>
      perms3.all (fun b =>
        perms3.all (fun c =>
          (a == b) || (a == c) || (b == c) || hasFix a || hasFix b || hasFix c))) = true := by
  decide

private lemma fin3_perm_has_fixed_of_three_distinct
    (f g k : Fin 3 → Fin 3)
    (hf : Function.Injective f) (hg : Function.Injective g) (hk : Function.Injective k)
    (hfg : f ≠ g) (hfk : f ≠ k) (hgk : g ≠ k) :
    (∃ i : Fin 3, f i = i) ∨ (∃ i : Fin 3, g i = i) ∨ (∃ i : Fin 3, k i = i) := by
  let perms3 : List (Nat × Nat × Nat) :=
    [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
  have hmem : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → (a.val, b.val, c.val) ∈ perms3 := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [perms3]
  have htupl : ∀ u : Fin 3 → Fin 3, Function.Injective u →
      ((u 0).val, (u 1).val, (u 2).val) ∈ perms3 := by
    intro u hu
    exact hmem _ _ _
      (fun he => by have := hu he; omega)
      (fun he => by have := hu he; omega)
      (fun he => by have := hu he; omega)
  have hne_tupl : ∀ u v : Fin 3 → Fin 3, u ≠ v →
      ((u 0).val, (u 1).val, (u 2).val) ≠ ((v 0).val, (v 1).val, (v 2).val) := by
    intro u v huv heq
    apply huv
    funext i
    fin_cases i
    · exact Fin.ext (congrArg Prod.fst heq)
    · exact Fin.ext (congrArg (fun p => p.2.1) heq)
    · exact Fin.ext (congrArg (fun p => p.2.2) heq)
  have h0 := (List.all_eq_true.mp fin3_perm_has_fixed_aux) _ (htupl f hf)
  have h1 := (List.all_eq_true.mp h0) _ (htupl g hg)
  have h2 := (List.all_eq_true.mp h1) _ (htupl k hk)
  dsimp only at h2
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  have hne_fg := hne_tupl f g hfg
  have hne_fk := hne_tupl f k hfk
  have hne_gk := hne_tupl g k hgk
  rcases h2 with (((((heq | heq) | heq) | ((h0 | h1) | h2)) | ((h0 | h1) | h2)) | ((h0 | h1) | h2))
  · exact False.elim (hne_fg heq)
  · exact False.elim (hne_fk heq)
  · exact False.elim (hne_gk heq)
  · exact Or.inl ⟨0, Fin.ext h0⟩
  · exact Or.inl ⟨1, Fin.ext h1⟩
  · exact Or.inl ⟨2, Fin.ext h2⟩
  · exact Or.inr (Or.inl ⟨0, Fin.ext h0⟩)
  · exact Or.inr (Or.inl ⟨1, Fin.ext h1⟩)
  · exact Or.inr (Or.inl ⟨2, Fin.ext h2⟩)
  · exact Or.inr (Or.inr ⟨0, Fin.ext h0⟩)
  · exact Or.inr (Or.inr ⟨1, Fin.ext h1⟩)
  · exact Or.inr (Or.inr ⟨2, Fin.ext h2⟩)

private lemma exists_e255_in_class_of_card_three {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (hcard : ∀ a : G, Nat.card {x : G // r.r x a} = 3) (a : G) :
    ∃ u : G, r.r u a ∧ u = ((u ◇ u) ◇ u) ◇ u := by
  let C := {v : G // r.r v a}
  let A := {p : G // r.r p ((a ◇ a) ◇ a)}
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype A := Fintype.ofFinite A
  have hcC : Fintype.card C = 3 := by rw [← Nat.card_eq_fintype_card]; exact hcard a
  have hcA : Fintype.card A = 3 := by rw [← Nat.card_eq_fintype_card]; exact hcard ((a ◇ a) ◇ a)
  let eC : C ≃ Fin 3 := Fintype.equivFinOfCardEq hcC
  let eA : Fin 3 ≃ A := (Fintype.equivFinOfCardEq hcA).symm
  let act : A → Fin 3 → Fin 3 := fun p i =>
    eC ⟨p.val ◇ (eC.symm i).val, fixer_preserves_class r hc hq p.property (eC.symm i).property⟩
  have hact_inj : ∀ p : A, Function.Injective (act p) := by
    intro p i j hij
    have h1 := eC.injective hij
    have h2 : (eC.symm i).val = (eC.symm j).val := left_injective h p.val (congrArg Subtype.val h1)
    exact eC.symm.injective (Subtype.ext h2)
  have hact_dist : ∀ p q : A, p ≠ q → act p ≠ act q := by
    intro p q hpq heq
    apply hpq
    apply Subtype.ext
    apply fiber_perm_injective h r hc hq p.property q.property
    intro v hv
    have h1 := congrFun heq (eC ⟨v, hv⟩)
    have h2 := congrArg Subtype.val (eC.injective h1)
    simpa only [Equiv.symm_apply_apply] using h2
  have hfix := fin3_perm_has_fixed_of_three_distinct
    (act (eA 0)) (act (eA 1)) (act (eA 2))
    (hact_inj (eA 0)) (hact_inj (eA 1)) (hact_inj (eA 2))
    (hact_dist _ _ (fun he => by have := eA.injective he; omega))
    (hact_dist _ _ (fun he => by have := eA.injective he; omega))
    (hact_dist _ _ (fun he => by have := eA.injective he; omega))
  have from_fix : ∀ (p : A) (i : Fin 3), act p i = i →
      ∃ u : G, r.r u a ∧ u = ((u ◇ u) ◇ u) ◇ u := by
    intro p i hi
    let u := eC.symm i
    have hpu : p.val ◇ u.val = u.val := by
      have h1 := congrArg eC.symm hi
      have h2 := congrArg Subtype.val h1
      simpa only [act, Equiv.symm_apply_apply] using h2
    have hdp := diagonal_preimage h hpu
    rw [hdp] at hpu
    exact ⟨u.val, u.property, hpu.symm⟩
  rcases hfix with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact from_fix (eA 0) i hi
  · exact from_fix (eA 1) i hi
  · exact from_fix (eA 2) i hi

/-- No E677 magma exists of cardinality 2. -/
private lemma no_e677_of_card_two {M : Type} [Magma M] [Finite M]
    (h : Equation677 M) (hc : Nat.card M = 2) : False := by
  let _ : Fintype M := Fintype.ofFinite M
  have hcF : Fintype.card M = 2 := by rw [← Nat.card_eq_fintype_card]; exact hc
  let e : M ≃ Fin 2 := Fintype.equivFinOfCardEq hcF
  let op : Fin 2 → Fin 2 → Fin 2 := fun x y => e (e.symm x ◇ e.symm y)
  have hop : ∀ x y : Fin 2, x = op y (op x (op (op y x) y)) := by
    intro x y
    have hx := congrArg e (h (e.symm x) (e.symm y))
    simpa only [op, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hx
  have hno : ∀ a00 a01 a10 a11 : Fin 2,
      ¬ (∀ x y : Fin 2,
        let f : Fin 2 → Fin 2 → Fin 2 := fun i j =>
          match i.val, j.val with
          | 0, 0 => a00 | 0, _ => a01 | _, 0 => a10 | _, _ => a11
        x = f y (f x (f (f y x) y))) := by
    decide
  apply hno (op 0 0) (op 0 1) (op 1 0) (op 1 1)
  intro x y
  have heq : ∀ i j : Fin 2,
      (match i.val, j.val with
       | 0, 0 => op 0 0 | 0, _ => op 0 1 | _, 0 => op 1 0 | _, _ => op 1 1) = op i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [heq]
  exact hop x y

/-- No E677 magma exists of cardinality 3. -/
private lemma no_e677_of_card_three {M : Type} [Magma M] [Finite M]
    (h : Equation677 M) (hc : Nat.card M = 3) : False := by
  let _ : Fintype M := Fintype.ofFinite M
  have hcF : Fintype.card M = 3 := by rw [← Nat.card_eq_fintype_card]; exact hc
  let e : M ≃ Fin 3 := Fintype.equivFinOfCardEq hcF
  let op : Fin 3 → Fin 3 → Fin 3 := fun x y => e (e.symm x ◇ e.symm y)
  have hop : ∀ x y : Fin 3, x = op y (op x (op (op y x) y)) := by
    intro x y
    have hx := congrArg e (h (e.symm x) (e.symm y))
    simpa only [op, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hx
  have hinj : ∀ y : Fin 3, Function.Injective (op y) := by
    intro y a b hab
    exact e.symm.injective (left_injective h (e.symm y) (e.injective hab))
  let perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
    [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
  have hmem : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → (a, b, c) ∈ perms3 := by
    decide
  have hrow : ∀ y : Fin 3, (op y 0, op y 1, op y 2) ∈ perms3 := by
    intro y
    exact hmem _ _ _
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
  let app3 (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
    match i.val with | 0 => p.1 | 1 => p.2.1 | _ => p.2.2
  have hcheck :
      perms3.all (fun r0 =>
        perms3.all (fun r1 =>
          perms3.all (fun r2 =>
            let tbl (i j : Fin 3) : Fin 3 :=
              match i.val with | 0 => app3 r0 j | 1 => app3 r1 j | _ => app3 r2 j
            !(([0, 1, 2] : List (Fin 3)).all (fun x =>
              ([0, 1, 2] : List (Fin 3)).all (fun y =>
                x == tbl y (tbl x (tbl (tbl y x) y)))))))) = true := by
    decide
  have h0 := (List.all_eq_true.mp hcheck) _ (hrow 0)
  have h1 := (List.all_eq_true.mp h0) _ (hrow 1)
  have h2 := (List.all_eq_true.mp h1) _ (hrow 2)
  dsimp only at h2
  rw [Bool.not_eq_true'] at h2
  apply Bool.false_ne_true
  rw [← h2]
  have htbl : ∀ i j : Fin 3,
      (match i.val with
       | 0 => app3 (op 0 0, op 0 1, op 0 2) j
       | 1 => app3 (op 1 0, op 1 1, op 1 2) j
       | _ => app3 (op 2 0, op 2 1, op 2 2) j) = op i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  rw [List.all_eq_true]
  intro x _
  rw [List.all_eq_true]
  intro y _
  simp only [htbl, beq_iff_eq]
  exact hop x y

/-- Helper lemma: no triple of rows (r0, r1, r2) of a 4-element E677 magma exists
when row 0 is in canonical form. Evaluated purely on Nat tuples for fast kernel reduction. -/
private lemma fin4_no_e677_triple_aux :
    let perms4 : List (Nat × Nat × Nat × Nat) :=
      [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
       (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
       (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
       (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
    let canon7 : List (Nat × Nat × Nat × Nat) :=
      [(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)]
    let app (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
      if i == 0 then p.1 else if i == 1 then p.2.1 else if i == 2 then p.2.2.1 else p.2.2.2
    let inv (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
      if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3
    let noClash (p q : Nat × Nat × Nat × Nat) : Bool :=
      (p != q) &&
      !(p.1 == 0 && q.1 == 0) &&
      !(p.2.1 == 1 && q.2.1 == 1) &&
      !(p.2.2.1 == 2 && q.2.2.1 == 2) &&
      !(p.2.2.2 == 3 && q.2.2.2 == 3)
    let ok2 (r0 r1 : Nat × Nat × Nat × Nat) : Bool :=
      noClash r0 r1 &&
      let row (i : Nat) := if i == 0 then r0 else r1
      let chk (x y : Nat) : Bool :=
        let z := app (row y) x
        if z < 2 then app (row x) (app (row z) y) == inv (row y) x else true
      chk 0 0 && chk 0 1 && chk 1 0 && chk 1 1
    let ok3 (r0 r1 r2 : Nat × Nat × Nat × Nat) : Bool :=
      noClash r0 r2 && noClash r1 r2 &&
      let row (i : Nat) := if i == 0 then r0 else if i == 1 then r1 else r2
      let chk (x y : Nat) : Bool :=
        let z := app (row y) x
        if z < 3 then app (row x) (app (row z) y) == inv (row y) x else true
      chk 0 0 && chk 0 1 && chk 0 2 &&
      chk 1 0 && chk 1 1 && chk 1 2 &&
      chk 2 0 && chk 2 1 && chk 2 2
    canon7.all (fun r0 =>
      perms4.all (fun r1 =>
        (!ok2 r0 r1) || perms4.all (fun r2 => !ok3 r0 r1 r2))) = true := by
  decide

private lemma fin4_mem_perms4F (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (a, b, c, d) ∈
      ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
        (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
        (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
        (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin4_canon_toNat :
    ([(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).all (fun p =>
      ([(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)] :
        List (Nat × Nat × Nat × Nat)).contains (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)) = true := by
  decide

private lemma fin4_perms_toNat :
    ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
      (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
      (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
      (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).all (fun p =>
      ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
        (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
        (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
        (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Nat × Nat × Nat × Nat)).contains (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)) = true := by
  decide

private lemma fin4_perms_inv_ok :
    ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
      (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
      (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
      (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).all (fun p =>
      ([0, 1, 2, 3] : List (Fin 4)).all (fun v =>
        let iv := if p.1.val == v.val then 0 else if p.2.1.val == v.val then 1 else if p.2.2.1.val == v.val then 2 else 3
        (iv < 4) && ((if iv == 0 then p.1 else if iv == 1 then p.2.1 else if iv == 2 then p.2.2.1 else p.2.2.2) == v))) = true := by
  decide

/-- Given an E677 operation on Fin 4 whose row 0 is in canonical form, derive False
using fin4_no_e677_triple_aux. Taking op as a parameter keeps it opaque during reduction. -/
private lemma fin4_no_e677_of_canon
    (op : Fin 4 → Fin 4 → Fin 4)
    (hop : ∀ x y : Fin 4, x = op y (op x (op (op y x) y)))
    (hinj : ∀ y : Fin 4, Function.Injective (op y))
    (hdistinct : ∀ a b : Fin 4, a ≠ b →
      (op a 0, op a 1, op a 2, op a 3) ≠ (op b 0, op b 1, op b 2, op b 3))
    (hdisj_fix : ∀ a b i : Fin 4, a ≠ b → op a i = i → op b i ≠ i)
    (hrow0_canonF : (op 0 0, op 0 1, op 0 2, op 0 3) ∈
      ([(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4))) : False := by
  let toNat4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Nat × Nat × Nat × Nat :=
    (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)
  have hrow_memF : ∀ y : Fin 4, (op y 0, op y 1, op y 2, op y 3) ∈
      ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
        (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
        (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
        (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
    intro y
    exact fin4_mem_perms4F _ _ _ _
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
      (fun he => by have := hinj y he; omega)
  obtain ⟨r0, hr0_eq⟩ : ∃ r0, r0 = toNat4 (op 0 0, op 0 1, op 0 2, op 0 3) := ⟨_, rfl⟩
  obtain ⟨r1, hr1_eq⟩ : ∃ r1, r1 = toNat4 (op 1 0, op 1 1, op 1 2, op 1 3) := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2, r2 = toNat4 (op 2 0, op 2 1, op 2 2, op 2 3) := ⟨_, rfl⟩
  have hr0_mem : r0 ∈
      ([(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)] :
        List (Nat × Nat × Nat × Nat)) := by
    rw [hr0_eq]; exact List.mem_of_elem_eq_true ((List.all_eq_true.mp fin4_canon_toNat) _ hrow0_canonF)
  have hr1_mem : r1 ∈
      ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
        (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
        (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
        (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Nat × Nat × Nat × Nat)) := by
    rw [hr1_eq]; exact List.mem_of_elem_eq_true ((List.all_eq_true.mp fin4_perms_toNat) _ (hrow_memF 1))
  have hr2_mem : r2 ∈
      ([(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
        (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
        (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
        (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)] :
        List (Nat × Nat × Nat × Nat)) := by
    rw [hr2_eq]; exact List.mem_of_elem_eq_true ((List.all_eq_true.mp fin4_perms_toNat) _ (hrow_memF 2))
  have hnc_nat : ∀ a b : Fin 4, a ≠ b →
      let p := toNat4 (op a 0, op a 1, op a 2, op a 3)
      let q := toNat4 (op b 0, op b 1, op b 2, op b 3)
      ((p != q) &&
        !(p.1 == 0 && q.1 == 0) &&
        !(p.2.1 == 1 && q.2.1 == 1) &&
        !(p.2.2.1 == 2 && q.2.2.1 == 2) &&
        !(p.2.2.2 == 3 && q.2.2.2 == 3)) = true := by
    intro a b hab
    have hd : toNat4 (op a 0, op a 1, op a 2, op a 3) ≠ toNat4 (op b 0, op b 1, op b 2, op b 3) := by
      intro heq
      apply hdistinct a b hab
      ext
      · exact congrArg Prod.fst heq
      · exact congrArg (fun p => p.2.1) heq
      · exact congrArg (fun p => p.2.2.1) heq
      · exact congrArg (fun p => p.2.2.2) heq
    simp only [toNat4, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨hd, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hx : (op a 0).val = 0
      · exact Or.inr (fun hy => hdisj_fix a b 0 hab (Fin.ext hx) (Fin.ext hy))
      · exact Or.inl hx
    · by_cases hx : (op a 1).val = 1
      · exact Or.inr (fun hy => hdisj_fix a b 1 hab (Fin.ext hx) (Fin.ext hy))
      · exact Or.inl hx
    · by_cases hx : (op a 2).val = 2
      · exact Or.inr (fun hy => hdisj_fix a b 2 hab (Fin.ext hx) (Fin.ext hy))
      · exact Or.inl hx
    · by_cases hx : (op a 3).val = 3
      · exact Or.inr (fun hy => hdisj_fix a b 3 hab (Fin.ext hx) (Fin.ext hy))
      · exact Or.inl hx
  have hinv_eq : ∀ (x y : Fin 4),
      let p := toNat4 (op y 0, op y 1, op y 2, op y 3)
      let iv := if p.1 == x.val then 0 else if p.2.1 == x.val then 1 else if p.2.2.1 == x.val then 2 else 3
      (op x (op (op y x) y)).val = iv := by
    intro x y
    have hstep := (List.all_eq_true.mp ((List.all_eq_true.mp fin4_perms_inv_ok) _ (hrow_memF y))) x (by fin_cases x <;> decide)
    dsimp only at hstep
    rw [Bool.and_eq_true] at hstep
    have hlt : (if (op y 0).val == x.val then 0 else if (op y 1).val == x.val then 1 else if (op y 2).val == x.val then 2 else 3) < 4 :=
      of_decide_eq_true hstep.1
    have heq := beq_iff_eq.mp hstep.2
    have hmatch : ∀ (iv : Nat) (h4 : iv < 4),
        (if iv == 0 then op y 0 else if iv == 1 then op y 1 else if iv == 2 then op y 2 else op y 3) = op y ⟨iv, h4⟩ := by
      intro iv h4; interval_cases iv <;> rfl
    rw [hmatch _ hlt] at heq
    have hfin : op x (op (op y x) y) = ⟨_, hlt⟩ := by
      apply hinj y
      rw [heq]
      exact (hop x y).symm
    exact congrArg Fin.val hfin
  have happ_row2 : ∀ (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 4),
      (if j == 0 then (if i == 0 then r0 else r1).1
       else if j == 1 then (if i == 0 then r0 else r1).2.1
       else if j == 2 then (if i == 0 then r0 else r1).2.2.1
       else (if i == 0 then r0 else r1).2.2.2) = (op ⟨i, by omega⟩ ⟨j, hj⟩).val := by
    intro i hi j hj; interval_cases i <;> interval_cases j <;> simp only [hr0_eq, hr1_eq, toNat4] <;> rfl
  have happ_row3 : ∀ (i : Nat) (hi : i < 3) (j : Nat) (hj : j < 4),
      (if j == 0 then (if i == 0 then r0 else if i == 1 then r1 else r2).1
       else if j == 1 then (if i == 0 then r0 else if i == 1 then r1 else r2).2.1
       else if j == 2 then (if i == 0 then r0 else if i == 1 then r1 else r2).2.2.1
       else (if i == 0 then r0 else if i == 1 then r1 else r2).2.2.2) = (op ⟨i, by omega⟩ ⟨j, hj⟩).val := by
    intro i hi j hj; interval_cases i <;> interval_cases j <;> simp only [hr0_eq, hr1_eq, hr2_eq, toNat4] <;> rfl
  have hchk2 : ∀ (x y : Fin 2),
      let app (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
        if i == 0 then p.1 else if i == 1 then p.2.1 else if i == 2 then p.2.2.1 else p.2.2.2
      let inv (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
        if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3
      let row (i : Nat) := if i == 0 then r0 else r1
      let z := app (row y.val) x.val
      (if z < 2 then app (row x.val) (app (row z) y.val) == inv (row y.val) x.val else true) = true := by
    intro x y app inv row z
    have happ_r : ∀ (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 4),
        app (row i) j = (op ⟨i, by omega⟩ ⟨j, hj⟩).val := by
      intro i hi j hj; exact happ_row2 i hi j hj
    have hz_eq : z = (op ⟨y.val, by omega⟩ ⟨x.val, by omega⟩).val :=
      happ_r y.val y.isLt x.val (by omega)
    split_ifs with hz
    · rw [beq_iff_eq]
      have h1 : app (row z) y.val = (op ⟨z, by omega⟩ ⟨y.val, by omega⟩).val :=
        happ_r z hz y.val (by omega)
      rw [h1, happ_r x.val x.isLt _ (op _ _).isLt]
      have hfin : (⟨z, by omega⟩ : Fin 4) = op ⟨y.val, by omega⟩ ⟨x.val, by omega⟩ :=
        Fin.ext hz_eq
      rw [hfin]
      fin_cases y
      · change _ = if r0.1 == x.val then 0 else if r0.2.1 == x.val then 1 else if r0.2.2.1 == x.val then 2 else 3
        simp only [hr0_eq, toNat4]; exact hinv_eq ⟨x.val, by omega⟩ 0
      · change _ = if r1.1 == x.val then 0 else if r1.2.1 == x.val then 1 else if r1.2.2.1 == x.val then 2 else 3
        simp only [hr1_eq, toNat4]; exact hinv_eq ⟨x.val, by omega⟩ 1
    · rfl
  have hchk3 : ∀ (x y : Fin 3),
      let app (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
        if i == 0 then p.1 else if i == 1 then p.2.1 else if i == 2 then p.2.2.1 else p.2.2.2
      let inv (p : Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
        if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3
      let row (i : Nat) := if i == 0 then r0 else if i == 1 then r1 else r2
      let z := app (row y.val) x.val
      (if z < 3 then app (row x.val) (app (row z) y.val) == inv (row y.val) x.val else true) = true := by
    intro x y app inv row z
    have happ_r : ∀ (i : Nat) (hi : i < 3) (j : Nat) (hj : j < 4),
        app (row i) j = (op ⟨i, by omega⟩ ⟨j, hj⟩).val := by
      intro i hi j hj; exact happ_row3 i hi j hj
    have hz_eq : z = (op ⟨y.val, by omega⟩ ⟨x.val, by omega⟩).val :=
      happ_r y.val y.isLt x.val (by omega)
    split_ifs with hz
    · rw [beq_iff_eq]
      have h1 : app (row z) y.val = (op ⟨z, by omega⟩ ⟨y.val, by omega⟩).val :=
        happ_r z hz y.val (by omega)
      rw [h1, happ_r x.val x.isLt _ (op _ _).isLt]
      have hfin : (⟨z, by omega⟩ : Fin 4) = op ⟨y.val, by omega⟩ ⟨x.val, by omega⟩ :=
        Fin.ext hz_eq
      rw [hfin]
      fin_cases y
      · change _ = if r0.1 == x.val then 0 else if r0.2.1 == x.val then 1 else if r0.2.2.1 == x.val then 2 else 3
        simp only [hr0_eq, toNat4]; exact hinv_eq ⟨x.val, by omega⟩ 0
      · change _ = if r1.1 == x.val then 0 else if r1.2.1 == x.val then 1 else if r1.2.2.1 == x.val then 2 else 3
        simp only [hr1_eq, toNat4]; exact hinv_eq ⟨x.val, by omega⟩ 1
      · change _ = if r2.1 == x.val then 0 else if r2.2.1 == x.val then 1 else if r2.2.2.1 == x.val then 2 else 3
        simp only [hr2_eq, toNat4]; exact hinv_eq ⟨x.val, by omega⟩ 2
    · rfl
  have h01 : ((r0 != r1) && !(r0.1 == 0 && r1.1 == 0) && !(r0.2.1 == 1 && r1.2.1 == 1) &&
      !(r0.2.2.1 == 2 && r1.2.2.1 == 2) && !(r0.2.2.2 == 3 && r1.2.2.2 == 3)) = true := by
    rw [hr0_eq, hr1_eq]; exact hnc_nat 0 1 (by decide)
  have h02 : ((r0 != r2) && !(r0.1 == 0 && r2.1 == 0) && !(r0.2.1 == 1 && r2.2.1 == 1) &&
      !(r0.2.2.1 == 2 && r2.2.2.1 == 2) && !(r0.2.2.2 == 3 && r2.2.2.2 == 3)) = true := by
    rw [hr0_eq, hr2_eq]; exact hnc_nat 0 2 (by decide)
  have h12 : ((r1 != r2) && !(r1.1 == 0 && r2.1 == 0) && !(r1.2.1 == 1 && r2.2.1 == 1) &&
      !(r1.2.2.1 == 2 && r2.2.2.1 == 2) && !(r1.2.2.2 == 3 && r2.2.2.2 == 3)) = true := by
    rw [hr1_eq, hr2_eq]; exact hnc_nat 1 2 (by decide)
  have hstep1 := (List.all_eq_true.mp fin4_no_e677_triple_aux) r0 hr0_mem
  have hstep2 := (List.all_eq_true.mp hstep1) r1 hr1_mem
  rw [Bool.or_eq_true, Bool.not_eq_true'] at hstep2
  rcases hstep2 with hbad | hstep2
  · apply Bool.false_ne_true
    rw [← hbad]
    rw [Bool.and_eq_true]
    refine ⟨h01, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk2 0 0, hchk2 0 1⟩, hchk2 1 0⟩, hchk2 1 1⟩
  · have hstep3 := (List.all_eq_true.mp hstep2) r2 hr2_mem
    rw [Bool.not_eq_true'] at hstep3
    apply Bool.false_ne_true
    rw [← hstep3]
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨h02, h12⟩, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hchk3 0 0, hchk3 0 1⟩, hchk3 0 2⟩, hchk3 1 0⟩, hchk3 1 1⟩, hchk3 1 2⟩,
      hchk3 2 0⟩, hchk3 2 1⟩, hchk3 2 2⟩

private lemma fin4_stab0_props :
    let stab0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]
    let app4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
      match i.val with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2
    let inv4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
      if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3
    stab0.all (fun p =>
      (([0, 1, 2, 3] : List (Fin 4)).all (fun x =>
        (app4 p (inv4 p x) == x) && (inv4 p (app4 p x) == x))) &&
      (inv4 p 0 == 0)) = true := by
  decide

/-- No E677 magma exists of cardinality 4.
Conjugating by a permutation fixing 0 puts row 0 into one of 7 canonical permutations of Fin 4;
no triple of rows (r0, r1, r2) with disjoint fixed points satisfies the partial E677 equations
on {0, 1, 2}. -/
private lemma no_e677_of_card_four {M : Type} [Magma M] [Finite M]
    (h : Equation677 M) (hc : Nat.card M = 4) : False := by
  let _ : Fintype M := Fintype.ofFinite M
  have hcF : Fintype.card M = 4 := by rw [← Nat.card_eq_fintype_card]; exact hc
  let e : M ≃ Fin 4 := Fintype.equivFinOfCardEq hcF
  let op0 : Fin 4 → Fin 4 → Fin 4 := fun x y => e (e.symm x ◇ e.symm y)
  have hop0 : ∀ x y : Fin 4, x = op0 y (op0 x (op0 (op0 y x) y)) := by
    intro x y
    have hx := congrArg e (h (e.symm x) (e.symm y))
    simpa only [op0, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hx
  have hinj0 : ∀ y : Fin 4, Function.Injective (op0 y) := by
    intro y a b hab
    exact e.symm.injective (left_injective h (e.symm y) (e.injective hab))
  let perms4F : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
     (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
     (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
     (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
  let canon7F : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3),(1,0,2,3),(0,2,1,3),(1,0,3,2),(1,2,0,3),(0,2,3,1),(1,2,3,0)]
  let stab0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]
  let app4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
    match i.val with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2
  let inv4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
    if p.1 == i then 0 else if p.2.1 == i then 1 else if p.2.2.1 == i then 2 else 3
  let conj4 (t p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    (app4 t (app4 p (inv4 t 0)), app4 t (app4 p (inv4 t 1)),
     app4 t (app4 p (inv4 t 2)), app4 t (app4 p (inv4 t 3)))
  have hconj_ex :
      perms4F.all (fun p => stab0.any (fun t => canon7F.contains (conj4 t p))) = true := by decide
  have hrow0_memF : (op0 0 0, op0 0 1, op0 0 2, op0 0 3) ∈ perms4F :=
    fin4_mem_perms4F _ _ _ _
      (fun he => by have := hinj0 0 he; omega)
      (fun he => by have := hinj0 0 he; omega)
      (fun he => by have := hinj0 0 he; omega)
      (fun he => by have := hinj0 0 he; omega)
      (fun he => by have := hinj0 0 he; omega)
      (fun he => by have := hinj0 0 he; omega)
  have ht_ex := List.any_eq_true.mp ((List.all_eq_true.mp hconj_ex) _ hrow0_memF)
  obtain ⟨t, ht_mem, ht_canon⟩ := ht_ex
  have ht_all := (List.all_eq_true.mp fin4_stab0_props) t ht_mem
  dsimp only at ht_all
  rw [Bool.and_eq_true, beq_iff_eq] at ht_all
  have ht_zero : inv4 t 0 = 0 := ht_all.2
  have ht_inv_left : ∀ x : Fin 4, app4 t (inv4 t x) = x := by
    intro x
    have hx := (List.all_eq_true.mp ht_all.1) x (by fin_cases x <;> decide)
    rw [Bool.and_eq_true] at hx
    exact beq_iff_eq.mp hx.1
  have ht_inv_right : ∀ x : Fin 4, inv4 t (app4 t x) = x := by
    intro x
    have hx := (List.all_eq_true.mp ht_all.1) x (by fin_cases x <;> decide)
    rw [Bool.and_eq_true] at hx
    exact beq_iff_eq.mp hx.2
  let op : Fin 4 → Fin 4 → Fin 4 := fun x y => app4 t (op0 (inv4 t x) (inv4 t y))
  have hop : ∀ x y : Fin 4, x = op y (op x (op (op y x) y)) := by
    intro x y
    have hx := hop0 (inv4 t x) (inv4 t y)
    have hx' := congrArg (app4 t) hx
    simpa only [op, ht_inv_left, ht_inv_right] using hx'
  have hinj : ∀ y : Fin 4, Function.Injective (op y) := by
    intro y a b hab
    have h1 := congrArg (inv4 t) hab
    simp only [op, ht_inv_right] at h1
    have h2 := hinj0 (inv4 t y) h1
    have h3 := congrArg (app4 t) h2
    simpa only [ht_inv_left] using h3
  have hrow0_canonF : (op 0 0, op 0 1, op 0 2, op 0 3) ∈ canon7F := by
    have hceq : (op 0 0, op 0 1, op 0 2, op 0 3) = conj4 t (op0 0 0, op0 0 1, op0 0 2, op0 0 3) := by
      have h0 : ∀ i : Fin 4, op 0 i = app4 t (app4 (op0 0 0, op0 0 1, op0 0 2, op0 0 3) (inv4 t i)) := by
        intro i
        simp only [op, ht_zero]
        cases hvi : inv4 t i with
        | mk v hv =>
          match v, hv with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => rfl
      simp only [conj4, h0]
    rw [hceq]
    exact List.mem_of_elem_eq_true ht_canon
  have hdistinct : ∀ a b : Fin 4, a ≠ b →
      (op a 0, op a 1, op a 2, op a 3) ≠ (op b 0, op b 1, op b 2, op b 3) := by
    intro a b hab heq
    apply hab
    have hall : ∀ v : Fin 4, op a v = op b v := by
      intro v
      fin_cases v
      · exact congrArg Prod.fst heq
      · exact congrArg (fun p => p.2.1) heq
      · exact congrArg (fun p => p.2.2.1) heq
      · exact congrArg (fun p => p.2.2.2) heq
    have h0all : ∀ w : M, e.symm (inv4 t a) ◇ w = e.symm (inv4 t b) ◇ w := by
      intro w
      have hw := hall (app4 t (e w))
      have hw' := congrArg (inv4 t) hw
      simp only [op, ht_inv_right] at hw'
      have hw'' := congrArg e.symm hw'
      simpa only [op0, Equiv.symm_apply_apply] using hw''
    have hrf := row_faithful h h0all
    have hinv_eq : inv4 t a = inv4 t b := e.symm.injective hrf
    have ha := congrArg (app4 t) hinv_eq
    simpa only [ht_inv_left] using ha
  have hdisj_fix : ∀ a b i : Fin 4, a ≠ b → op a i = i → op b i ≠ i := by
    intro a b i hab hai hbi
    apply hab
    have ha0 : e.symm (inv4 t a) ◇ e.symm (inv4 t i) = e.symm (inv4 t i) := by
      have h1 := congrArg (inv4 t) hai
      simp only [op, ht_inv_right] at h1
      have h2 := congrArg e.symm h1
      simpa only [op0, Equiv.symm_apply_apply] using h2
    have hb0 : e.symm (inv4 t b) ◇ e.symm (inv4 t i) = e.symm (inv4 t i) := by
      have h1 := congrArg (inv4 t) hbi
      simp only [op, ht_inv_right] at h1
      have h2 := congrArg e.symm h1
      simpa only [op0, Equiv.symm_apply_apply] using h2
    have hdp := (diagonal_preimage h ha0).trans (diagonal_preimage h hb0).symm
    have hinv_eq : inv4 t a = inv4 t b := e.symm.injective hdp
    have ha := congrArg (app4 t) hinv_eq
    simpa only [ht_inv_left] using ha
  exact fin4_no_e677_of_canon op hop hinj hdistinct hdisj_fix hrow0_canonF

/-- When the quotient has an idempotent e (i.e. r.r (e ◇ e) e), its congruence class
is an E677 submagma, so its cardinality cannot be 2, 3, or 4. -/
private lemma five_le_class_card_of_idempotent {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hne : r ≠ ⊥) {e : G} (he : r.r (e ◇ e) e) (a : G) :
    5 ≤ Nat.card {x : G // r.r x a} := by
  rw [class_card_eq h r hc a e]
  let S := {x : G // r.r x e}
  let _ : Magma S := ⟨fun x y => ⟨x.val ◇ y.val, r.trans (hc x.val y.val e e x.property y.property) he⟩⟩
  have hS : Equation677 S := by
    intro x y
    exact Subtype.ext (h x.val y.val)
  have hge2 : 2 ≤ Nat.card S := two_le_class_card h r hc hne e
  have hne2 : Nat.card S ≠ 2 := fun h2 => no_e677_of_card_two hS h2
  have hne3 : Nat.card S ≠ 3 := fun h3 => no_e677_of_card_three hS h3
  have hne4 : Nat.card S ≠ 4 := fun h4 => no_e677_of_card_four hS h4
  change 5 ≤ Nat.card S
  omega

/-- Fiber size 3 over an idempotent-free quotient. Every congruence class has cardinality 3,
contains at least one element satisfying E255, and E255 is not constant on congruence classes. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ e : G, ¬ r.r (e ◇ e) e) →
      (∀ a : G, Nat.card {x : G // r.r x a} = 3) →
      (∀ a : G, ∃ u : G, r.r u a ∧ u = ((u ◇ u) ◇ u) ◇ u) →
      ¬ (∀ u v : G, r.r u v → (u = ((u ◇ u) ◇ u) ◇ u ↔ v = ((v ◇ v) ◇ v) ◇ v)) →
      (∀ x p q : G, r.r p ((x ◇ x) ◇ x) → r.r q ((x ◇ x) ◇ x) →
        (∀ v : G, r.r v x → p ◇ v = q ◇ v) → p = q) →
      Equation255 G

/-- Fiber size at least 4 over an idempotent-free quotient, with uniform congruence class
cardinality and faithful fixer-class action on each fiber. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ e : G, ¬ r.r (e ◇ e) e) →
      (∀ a b : G, Nat.card {x : G // r.r x a} = Nat.card {x : G // r.r x b}) →
      (∀ a : G, 4 ≤ Nat.card {x : G // r.r x a}) →
      (∀ x p q : G, r.r p ((x ◇ x) ◇ x) → r.r q ((x ◇ x) ◇ x) →
        (∀ v : G, r.r v x → p ◇ v = q ◇ v) → p = q) →
      Equation255 G

/-- Fiber size at least 5 over a quotient containing an idempotent. Fiber sizes 2, 3, and 4
are excluded because the fiber of an idempotent is itself an E677 submagma. -/
def H3 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∃ e : G, r.r (e ◇ e) e) →
      (∀ a b : G, Nat.card {x : G // r.r x a} = Nat.card {x : G // r.r x b}) →
      (∀ a : G, 5 ≤ Nat.card {x : G // r.r x a}) →
      (∀ x p q : G, r.r p ((x ◇ x) ◇ x) → r.r q ((x ◇ x) ◇ x) →
        (∀ v : G, r.r v x → p ◇ v = q ◇ v) → p = q) →
      Equation255 G

theorem main :
    H1 → H2 → H3 →
      OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1.H2 := by
  intro h1 h2 h3 G _ _ hE r hc hne hnt hq
  have hEq : ∀ a b : G, Nat.card {x : G // r.r x a} = Nat.card {x : G // r.r x b} :=
    class_card_eq hE r hc
  have hFaith : ∀ x p q : G, r.r p ((x ◇ x) ◇ x) → r.r q ((x ◇ x) ◇ x) →
      (∀ v : G, r.r v x → p ◇ v = q ◇ v) → p = q :=
    fun _ _ _ hp hq' heq => fiber_perm_injective hE r hc hq hp hq' heq
  by_cases hG : Nonempty G
  · obtain ⟨a0⟩ := hG
    by_cases hidem : ∃ e : G, r.r (e ◇ e) e
    · obtain ⟨e, he⟩ := hidem
      have hge5 : ∀ a : G, 5 ≤ Nat.card {x : G // r.r x a} :=
        five_le_class_card_of_idempotent hE r hc hne he
      exact h3 G hE r hc hne hnt hq ⟨e, he⟩ hEq hge5 hFaith
    · push Not at hidem
      have hge2 : 2 ≤ Nat.card {x : G // r.r x a0} := two_le_class_card hE r hc hne a0
      by_cases hm2 : Nat.card {x : G // r.r x a0} = 2
      · have hall2 : ∀ a : G, Nat.card {x : G // r.r x a} = 2 :=
          fun a => (hEq a a0).trans hm2
        exact e255_of_fiber_card_two hE r hc hq hall2
      · by_cases hm3 : Nat.card {x : G // r.r x a0} = 3
        · have hall3 : ∀ a : G, Nat.card {x : G // r.r x a} = 3 :=
            fun a => (hEq a a0).trans hm3
          have hwit : ∀ a : G, ∃ u : G, r.r u a ∧ u = ((u ◇ u) ◇ u) ◇ u :=
            exists_e255_in_class_of_card_three hE r hc hq hall3
          by_cases hhom : ∀ u v : G, r.r u v → (u = ((u ◇ u) ◇ u) ◇ u ↔ v = ((v ◇ v) ◇ v) ◇ v)
          · intro x
            obtain ⟨u, hux, hu⟩ := hwit x
            exact (hhom u x hux).mp hu
          · exact h1 G hE r hc hne hnt hq hidem hall3 hwit hhom hFaith
        · have hge4 : ∀ a : G, 4 ≤ Nat.card {x : G // r.r x a} := by
            intro a
            rw [hEq a a0]
            omega
          exact h2 G hE r hc hne hnt hq hidem hEq hge4 hFaith
  · intro x
    exact False.elim (hG ⟨x⟩)

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R1
