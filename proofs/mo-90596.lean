import OMAStatements.S_mo_90596
import Mathlib

open OMA.S_mo_90596

private def buildArr {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) :
    Arr (Option I)
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some j => u Ω a i j
  | none, some i, some j => u Ω a i j
  | some i, none, none => v Ω a i
  | none, some i, none => v Ω a i
  | none, none, some i => v Ω a i
  | none, none, none => w Ω a

private lemma u_sym {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    (hΩ : ∀ x y, Ω x y = Ω y x) (ha : Sym a) (i j : I) :
    u Ω a i j = u Ω a j i := by
  unfold u
  rw [hΩ (some i) (some j)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ha.1 i j k

private lemma buildArr_sym {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    (hΩ : ∀ x y, Ω x y = Ω y x) (ha : Sym a) :
    Sym (buildArr Ω a) := by
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [buildArr, ha.1, u_sym hΩ ha]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [buildArr, ha.2, u_sym hΩ ha]

private lemma buildArr_bit {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    (ha : ∀ i j k, Bit (a i j k)) (hu : ∀ i j, Bit (u Ω a i j))
    (hv : ∀ i, Bit (v Ω a i)) (hw : Bit (w Ω a)) :
    ∀ x y z, Bit (buildArr Ω a x y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [buildArr, ha, hu, hv, hw]

private lemma buildArr_sum {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    (hΩ : ∀ x y, Ω x y = Ω y x) (ha : Sym a) :
    ∀ x y, ∑ z : Option I, buildArr Ω a x y z = Ω x y := by
  intro x y
  rw [Fintype.sum_option]
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [buildArr, w]
      ring
    | some j =>
      simp only [buildArr, v]
      have hsum : ∑ i : I, u Ω a j i = ∑ i : I, u Ω a i j :=
        Finset.sum_congr rfl fun i _ => u_sym hΩ ha j i
      rw [hΩ none (some j), hsum]
      ring
  | some i =>
    cases y with
    | none =>
      simp only [buildArr, v]
      ring
    | some j =>
      simp only [buildArr, u]
      ring

private lemma extends_eq_buildArr {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    {b : Arr (Option I)} (hb : Extends Ω a b) :
    b = buildArr Ω a := by
  rcases hb with ⟨⟨hsym, _, hmarg⟩, hinner⟩
  have h1 : ∀ i j, b (some i) (some j) none = u Ω a i j := by
    intro i j
    have hm := hmarg (some i) (some j)
    rw [Fintype.sum_option] at hm
    have hs : ∑ k : I, b (some i) (some j) (some k) = ∑ k : I, a i j k :=
      Finset.sum_congr rfl fun k _ => hinner i j k
    unfold u
    linarith
  have h2 : ∀ i, b (some i) none none = v Ω a i := by
    intro i
    have hm := hmarg (some i) none
    rw [Fintype.sum_option] at hm
    have hs : ∑ k : I, b (some i) none (some k) = ∑ k : I, u Ω a i k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsym.2 (some i) none (some k), h1 i k]
    unfold v
    linarith
  have h3 : b none none none = w Ω a := by
    have hm := hmarg none none
    rw [Fintype.sum_option] at hm
    have hs : ∑ k : I, b none none (some k) = ∑ k : I, v Ω a k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsym.2 none none (some k), hsym.1 none (some k) none, h2 k]
    unfold w
    linarith
  funext x y z
  cases x with
  | none =>
    cases y with
    | none =>
      cases z with
      | none => simpa [buildArr] using h3
      | some k =>
        rw [hsym.2 none none (some k), hsym.1 none (some k) none, h2 k]
        rfl
    | some j =>
      cases z with
      | none =>
        rw [hsym.1 none (some j) none, h2 j]
        rfl
      | some k =>
        rw [hsym.1 none (some j) (some k), hsym.2 (some j) none (some k), h1 j k]
        rfl
  | some i =>
    cases y with
    | none =>
      cases z with
      | none => simpa [buildArr] using h2 i
      | some k =>
        rw [hsym.2 (some i) none (some k), h1 i k]
        rfl
    | some j =>
      cases z with
      | none => simpa [buildArr] using h1 i j
      | some k => simpa [buildArr] using hinner i j k

theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  constructor
  · constructor
    · rintro ⟨hΩ, ha_sym, ha_bit, hu_bit, hv_bit, hw_bit⟩
      refine ⟨buildArr Ω a, ⟨buildArr_sym hΩ ha_sym, buildArr_bit ha_bit hu_bit hv_bit hw_bit,
        buildArr_sum hΩ ha_sym⟩, fun i j k => rfl⟩
    · rintro ⟨b, hb⟩
      have heq : b = buildArr Ω a := extends_eq_buildArr hb
      rcases hb with ⟨⟨hsym, hbit, hmarg⟩, hinner⟩
      have hΩ : ∀ x y, Ω x y = Ω y x := by
        intro x y
        rw [← hmarg x y, ← hmarg y x]
        exact Finset.sum_congr rfl fun z _ => hsym.1 x y z
      have ha_sym : Sym a := by
        constructor
        · intro i j k
          rw [← hinner i j k, ← hinner j i k, hsym.1]
        · intro i j k
          rw [← hinner i j k, ← hinner i k j, hsym.2]
      have ha_bit : ∀ i j k, Bit (a i j k) := by
        intro i j k
        rw [← hinner i j k]
        exact hbit (some i) (some j) (some k)
      have hu_bit : ∀ i j, Bit (u Ω a i j) := by
        intro i j
        have := hbit (some i) (some j) none
        rwa [heq] at this
      have hv_bit : ∀ i, Bit (v Ω a i) := by
        intro i
        have := hbit (some i) none none
        rwa [heq] at this
      have hw_bit : Bit (w Ω a) := by
        have := hbit none none none
        rwa [heq] at this
      exact ⟨hΩ, ha_sym, ha_bit, hu_bit, hv_bit, hw_bit⟩
  · intro b c hb hc
    rw [extends_eq_buildArr hb, extends_eq_buildArr hc]
