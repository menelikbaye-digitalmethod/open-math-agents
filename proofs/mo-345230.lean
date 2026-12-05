import OMAStatements.S_mo_345230
import Mathlib
open OMA.S_mo_345230

theorem OMA.solution : type_of% @OMA.S_mo_345230.main := by
  classical
  intro K R _ _ _ n X hX χ ε hε
  let A := Fin (n+1) → K
  let f : A → R := fun x => ∏ i, extendedChar (χ i) (ε i) (x i)
  let c : Kˣ → R := fun a => ∏ i, χ i (a : K)
  let P := X.filter normalized
  have hterm (a : Kˣ) (x : A) : f ((a : K) • x) = c a * f x := by
    unfold f c
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change extendedChar (χ i) (ε i) ((a : K) * x i) = _
    by_cases hi : x i = 0
    · by_cases hc : χ i = 1
      · simp [extendedChar, hi, hc, MulChar.one_apply a.isUnit]
      · simp [extendedChar, hi, hε i hc]
    · simp [extendedChar, hi, mul_ne_zero a.ne_zero hi, map_mul]
  have hmul (a b : Kˣ) : c (a * b) = c a * c b := by
    simp [c, map_mul, Finset.prod_mul_distrib]
  have horth : (∑ a : Kˣ, c a) =
      if ∀ a : Kˣ, c a = 1 then ((Fintype.card K - 1 : ℕ) : R) else 0 := by
    split_ifs with h
    · simp [h, Fintype.card_units]
    · push Not at h
      obtain ⟨b, hb⟩ := h
      let S : R := ∑ a : Kˣ, c a
      have hs : c b * S = S := by
        calc
          c b * S = ∑ a : Kˣ, c (b * a) := by
            simp [S, Finset.mul_sum, hmul]
          _ = S := Equiv.sum_comp (Equiv.mulLeft b) c
      have hz : (c b - 1) * S = 0 := by rw [sub_mul, hs, one_mul, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hb)
  have hnorm (a : Kˣ) (p q : A) (hp : normalized p) (hq : normalized q)
      (h : (a : K) • p = q) : a = 1 ∧ p = q := by
    obtain ⟨i, hi, hpi⟩ := hp
    obtain ⟨j, hj, hqj⟩ := hq
    have hcoord (k : Fin (n+1)) : (a : K) * p k = q k := congrFun h k
    have hij : i = j := by
      rcases lt_trichotomy i j with hh | hh | hh
      · have hz := hcoord i
        rw [hi, hqj i hh, mul_one] at hz
        exact (a.ne_zero hz).elim
      · exact hh
      · have hz := hcoord j
        rw [hj, hpi j hh, mul_zero] at hz
        exact (zero_ne_one hz).elim
    subst j
    have ha : a = 1 := by
      apply Units.ext
      simpa only [hi, hj, mul_one, Units.val_one] using hcoord i
    exact ⟨ha, by simpa [ha] using h⟩
  let C := X.erase 0
  let t : {p // p ∈ P} × Kˣ → {x // x ∈ C} := fun z =>
    ⟨(z.2 : K) • z.1.1, Finset.mem_erase.mpr ⟨by
      obtain ⟨j, hj, _⟩ := (Finset.mem_filter.mp z.1.2).2
      intro hz
      have hh := congrFun hz j
      change (z.2 : K) * z.1.1 j = 0 at hh
      rw [hj, mul_one] at hh
      exact z.2.ne_zero hh,
      hX _ _ (Finset.mem_filter.mp z.1.2).1⟩⟩
  have ht : Function.Bijective t := by
    constructor
    · intro z w he
      have he' : (z.2 : K) • z.1.1 = (w.2 : K) • w.1.1 :=
        congrArg (fun x : {x // x ∈ C} => x.1) he
      have hs : (↑(w.2⁻¹ * z.2) : K) • z.1.1 = w.1.1 := by
        simpa [smul_smul] using congrArg (fun x : A => (↑(w.2⁻¹) : K) • x) he'
      obtain ⟨ha, hp⟩ := hnorm _ _ _ (Finset.mem_filter.mp z.1.2).2
        (Finset.mem_filter.mp w.1.2).2 hs
      exact Prod.ext (Subtype.ext hp) (inv_mul_eq_one.mp ha).symm
    · intro x
      have hx := Finset.mem_erase.mp x.2
      let I : Finset (Fin (n+1)) := Finset.univ.filter (fun i => x.1 i ≠ 0)
      have hI : I.Nonempty := by
        by_contra he
        apply hx.1
        funext i
        by_contra hi
        exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let j := I.min' hI
      have hj : x.1 j ≠ 0 := (Finset.mem_filter.mp (I.min'_mem hI)).2
      let a := Units.mk0 (x.1 j) hj
      let p : A := (↑(a⁻¹) : K) • x.1
      have hp : normalized p := by
        refine ⟨j, ?_, ?_⟩
        · change (↑(a⁻¹) : K) * x.1 j = 1
          simp [a, hj]
        · intro i hi
          have hz : x.1 i = 0 := by
            by_contra hh
            exact (not_le_of_gt hi) (I.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
          change (↑(a⁻¹) : K) * x.1 i = 0
          rw [hz, mul_zero]
      refine ⟨(⟨p, Finset.mem_filter.mpr ⟨hX _ _ hx.2, hp⟩⟩, a), ?_⟩
      apply Subtype.ext
      change (a : K) • ((↑(a⁻¹) : K) • x.1) = x.1
      simp [smul_smul]
  have hv : f 0 = ∏ i, ε i := by
    change (∏ i, extendedChar (χ i) (ε i) (0 : K)) = _
    simp [extendedChar]
  have hsplit : ∑ x ∈ X, f x = (if 0 ∈ X then f 0 else 0) + ∑ x ∈ C, f x := by
    by_cases hz : 0 ∈ X
    · simpa only [if_pos hz, add_comm] using (Finset.sum_erase_add X f hz).symm
    · simp [hz, C, Finset.erase_eq_of_notMem]
  have hreindex : ∑ x ∈ C, f x = (∑ a : Kˣ, c a) * (∑ p ∈ P, f p) := by
    rw [Finset.sum_subtype C (F := inferInstance) (fun _ => Iff.rfl),
      Finset.sum_subtype P (F := inferInstance) (fun _ => Iff.rfl)]
    calc
      (∑ x : {x // x ∈ C}, f x.1) = ∑ z : {p // p ∈ P} × Kˣ, f (t z).1 :=
        (Equiv.sum_comp (Equiv.ofBijective t ht) (fun x => f x.1)).symm
      _ = ∑ p : {p // p ∈ P}, ∑ a : Kˣ, c a * f p.1 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ => hterm a p.1))
      _ = _ := by simp [Finset.sum_mul, Finset.mul_sum]
  change ∑ x ∈ X, f x = _
  rw [hsplit, hv, hreindex, horth]
  split_ifs <;> simp_all [c, P, f]
