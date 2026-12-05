import OMAStatements.S_mo_235376
import Mathlib

namespace Mo235376Helper

abbrev G : Type := Multiplicative (ℕ → ZMod 4)

def H (i : ℕ) : Subgroup G :=
  if i % 2 = 0 then
    { carrier := {x : G | ∀ j < i / 2, Multiplicative.toAdd x j = 0}
      mul_mem' := fun {a b} ha hb j hj => by
        change Multiplicative.toAdd a j + Multiplicative.toAdd b j = 0
        rw [ha j hj, hb j hj, add_zero]
      one_mem' := fun j _ => rfl
      inv_mem' := fun {a} ha j hj => by
        change -Multiplicative.toAdd a j = 0
        rw [ha j hj, neg_zero] }
  else
    { carrier := {x : G | (∀ j < i / 2, Multiplicative.toAdd x j = 0) ∧
        2 * Multiplicative.toAdd x (i / 2) = 0}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨fun j hj => ?_, ?_⟩
        · change Multiplicative.toAdd a j + Multiplicative.toAdd b j = 0
          rw [ha.1 j hj, hb.1 j hj, add_zero]
        · change 2 * (Multiplicative.toAdd a (i / 2) + Multiplicative.toAdd b (i / 2)) = 0
          rw [mul_add, ha.2, hb.2, add_zero]
      one_mem' := ⟨fun _ _ => rfl, by change 2 * (0 : ZMod 4) = 0; decide⟩
      inv_mem' := fun {a} ha => by
        refine ⟨fun j hj => ?_, ?_⟩
        · change -Multiplicative.toAdd a j = 0
          rw [ha.1 j hj, neg_zero]
        · change 2 * (-Multiplicative.toAdd a (i / 2)) = 0
          rw [mul_neg, ha.2, neg_zero] }

lemma mem_H_even (m : ℕ) (x : G) :
    x ∈ H (2 * m) ↔ ∀ j < m, Multiplicative.toAdd x j = 0 := by
  unfold H
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]

lemma mem_H_odd (m : ℕ) (x : G) :
    x ∈ H (2 * m + 1) ↔
      (∀ j < m, Multiplicative.toAdd x j = 0) ∧ 2 * Multiplicative.toAdd x m = 0 := by
  unfold H
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hdiv]

lemma H_strict_anti (i : ℕ) : H (i + 1) < H i := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [mem_H_even]
      rw [mem_H_odd] at hx
      exact hx.1
    · intro heq
      let x : G := Multiplicative.ofAdd (fun j => if j = m then (1 : ZMod 4) else 0)
      have hx1 : x ∈ H (2 * m) := by
        rw [mem_H_even]
        intro j hj
        simp [x, Nat.ne_of_lt hj]
      have hx2 : x ∉ H (2 * m + 1) := by
        rw [mem_H_odd]
        intro h
        have h2 := h.2
        simp [x] at h2
        revert h2
        decide
      rw [heq] at hx2
      exact hx2 hx1
  · refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, mem_H_even] at hx
      rw [mem_H_odd]
      refine ⟨fun j hj => hx j (by omega), ?_⟩
      rw [hx m (by omega), mul_zero]
    · intro heq
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      let x : G := Multiplicative.ofAdd (fun j => if j = m then (2 : ZMod 4) else 0)
      have hx1 : x ∈ H (2 * m + 1) := by
        rw [mem_H_odd]
        refine ⟨fun j hj => ?_, ?_⟩
        · simp [x, Nat.ne_of_lt hj]
        · simp [x]
          decide
      have hx2 : x ∉ H (2 * m + 1 + 1) := by
        rw [h2, mem_H_even]
        intro h
        have hm := h m (by omega)
        simp [x] at hm
        revert hm
        decide
      rw [heq] at hx2
      exact hx2 hx1

def shiftEquiv (i : ℕ) : H (i + 2) ≃* H i where
  toFun x := ⟨Multiplicative.ofAdd (fun j => Multiplicative.toAdd x.1 (j + 1)), by
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
      have hx : (x : G) ∈ H (2 * (m + 1)) := by rw [← h2]; exact x.2
      rw [mem_H_even] at hx ⊢
      intro j hj
      exact hx (j + 1) (by omega)
    · have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      have hx : (x : G) ∈ H (2 * (m + 1) + 1) := by rw [← h2]; exact x.2
      rw [mem_H_odd] at hx ⊢
      exact ⟨fun j hj => hx.1 (j + 1) (by omega), hx.2⟩⟩
  invFun y := ⟨Multiplicative.ofAdd (fun j => match j with | 0 => 0 | k + 1 => Multiplicative.toAdd y.1 k), by
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
      have hy : (y : G) ∈ H (2 * m) := y.2
      rw [mem_H_even] at hy
      rw [h2, mem_H_even]
      intro j hj
      cases j with
      | zero => rfl
      | succ k => exact hy k (by omega)
    · have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      have hy : (y : G) ∈ H (2 * m + 1) := y.2
      rw [mem_H_odd] at hy
      rw [h2, mem_H_odd]
      refine ⟨fun j hj => ?_, hy.2⟩
      cases j with
      | zero => rfl
      | succ k => exact hy.1 k (by omega)⟩
  left_inv x := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext j
    cases j with
    | zero =>
      rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
        have hx : (x : G) ∈ H (2 * (m + 1)) := by rw [← h2]; exact x.2
        rw [mem_H_even] at hx
        exact (hx 0 (by omega)).symm
      · have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
        have hx : (x : G) ∈ H (2 * (m + 1) + 1) := by rw [← h2]; exact x.2
        rw [mem_H_odd] at hx
        exact (hx.1 0 (by omega)).symm
    | succ k => rfl
  right_inv y := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext j
    rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext j
    rfl

lemma toAdd_sq_apply {K : Subgroup G} (x : K) (j : ℕ) :
    Multiplicative.toAdd (x ^ 2 : K).1 j =
      Multiplicative.toAdd x.1 j + Multiplicative.toAdd x.1 j := by
  simp [sq]

lemma even_has_sqrt (m : ℕ) : ∀ x : H (2 * m), x ^ 2 = 1 → ∃ y : H (2 * m), y ^ 2 = x := by
  intro x hx
  have hx' : ∀ j, 2 * Multiplicative.toAdd x.1 j = 0 := by
    intro j
    have h1 := congrFun (congrArg (fun z : H (2 * m) => Multiplicative.toAdd z.1) hx) j
    rw [toAdd_sq_apply, ← two_mul] at h1
    simpa using h1
  let yfun : ℕ → ZMod 4 := fun j => if Multiplicative.toAdd x.1 j = 2 then 1 else 0
  have hy_mem : Multiplicative.ofAdd yfun ∈ H (2 * m) := by
    rw [mem_H_even]
    intro j hj
    have hxj := (mem_H_even m x.1).mp x.2 j hj
    change (if Multiplicative.toAdd x.1 j = 2 then (1 : ZMod 4) else 0) = 0
    rw [hxj]
    decide
  refine ⟨⟨Multiplicative.ofAdd yfun, hy_mem⟩, ?_⟩
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  funext j
  rw [toAdd_sq_apply]
  have hxj := hx' j
  change yfun j + yfun j = Multiplicative.toAdd x.1 j
  dsimp [yfun]
  have hdec : ∀ v : ZMod 4, 2 * v = 0 →
      (if v = 2 then (1 : ZMod 4) else 0) + (if v = 2 then 1 else 0) = v := by decide
  exact hdec (Multiplicative.toAdd x.1 j) hxj

lemma odd_no_sqrt (m : ℕ) : ¬ ∀ x : H (2 * m + 1), x ^ 2 = 1 → ∃ y : H (2 * m + 1), y ^ 2 = x := by
  intro hall
  let xfun : ℕ → ZMod 4 := fun j => if j = m then 2 else 0
  have hx_mem : Multiplicative.ofAdd xfun ∈ H (2 * m + 1) := by
    rw [mem_H_odd]
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [xfun, Nat.ne_of_lt hj]
    · simp [xfun]
      decide
  let x : H (2 * m + 1) := ⟨Multiplicative.ofAdd xfun, hx_mem⟩
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext j
    rw [toAdd_sq_apply]
    change xfun j + xfun j = 0
    dsimp [xfun]
    split_ifs <;> decide
  rcases hall x hx2 with ⟨y, hy⟩
  have hy1 := congrFun (congrArg (fun z : H (2 * m + 1) => Multiplicative.toAdd z.1) hy) m
  rw [toAdd_sq_apply, ← two_mul] at hy1
  have hy2 : 2 * Multiplicative.toAdd y.1 m = 2 := by
    simpa [x, xfun] using hy1
  have hy3 : 2 * Multiplicative.toAdd y.1 m = 0 := ((mem_H_odd m y.1).mp y.2).2
  rw [hy3] at hy2
  revert hy2
  decide

lemma not_iso_even_odd (m1 m2 : ℕ) : IsEmpty (H (2 * m1) ≃* H (2 * m2 + 1)) := by
  refine ⟨fun e => odd_no_sqrt m2 ?_⟩
  intro x hx
  have hx' : (e.symm x) ^ 2 = 1 := by
    rw [← map_pow, hx, map_one]
  rcases even_has_sqrt m1 (e.symm x) hx' with ⟨y, hy⟩
  refine ⟨e y, ?_⟩
  rw [← map_pow, hy, MulEquiv.apply_symm_apply]

end Mo235376Helper

theorem OMA.solution : type_of% @OMA.S_mo_235376.main := by
  refine ⟨Mo235376Helper.G, inferInstance, Mo235376Helper.H, 2, by omega, ?_,
    Mo235376Helper.H_strict_anti, ?_, fun i => ⟨Mo235376Helper.shiftEquiv i⟩, ?_⟩
  · ext x
    simp [Mo235376Helper.mem_H_even 0]
  · intro i
    infer_instance
  · intro i
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · exact ⟨fun e => (Mo235376Helper.not_iso_even_odd m m).false e.symm⟩
    · have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2]
      exact Mo235376Helper.not_iso_even_odd (m + 1) m
