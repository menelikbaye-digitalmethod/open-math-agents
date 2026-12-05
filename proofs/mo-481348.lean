import OMAStatements.S_mo_481348

namespace OMA.P481348

open OMA.S_mo_481348

/-- Allowed transitions of the transition matrix with rows `1100, 1100, 1000, 1000`. -/
def ok (a b : Fin 4) : Prop := b = 0 ∨ (b = 1 ∧ a.val ≤ 1)

/-- The subshift. -/
def X0 : Set (ℕ → Fin 4) := {x | ∀ i, ok (x i) (x (i + 1))}

theorem X0_sft : IsSFT X0 := by
  refine ⟨2, {w | ¬ ok (w 0) (w 1)}, ?_⟩
  ext x
  simp only [X0, Set.mem_setOf_eq, not_not]
  constructor
  · intro h i
    have := h i
    simpa using this
  · intro h i
    have := h i
    simpa using this

theorem iter_shift {α : Type} (n : ℕ) (x : ℕ → α) : shift^[n] x = fun k => x (k + n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp only [shift]
    rw [show k + 1 + m = k + (m + 1) by omega]

theorem per_mul {x : ℕ → Fin 4} {n : ℕ} (hx : ∀ k, x (k + n) = x k) :
    ∀ q r, x (r + n * q) = x r := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [show r + n * (q + 1) = (r + n * q) + n by ring, hx, ih]

theorem per_mod {x : ℕ → Fin 4} {n : ℕ} (hx : ∀ k, x (k + n) = x k) (k : ℕ) :
    x k = x (k % n) := by
  conv_lhs => rw [← Nat.mod_add_div k n]
  exact per_mul hx _ _

theorem per_small {x : ℕ → Fin 4} {n : ℕ} (hn : 1 ≤ n) (hX : x ∈ X0)
    (hx : ∀ k, x (k + n) = x k) (k : ℕ) : (x k).val ≤ 1 := by
  rw [← hx k]
  simp only [X0, Set.mem_setOf_eq] at hX
  have h := hX (k + n - 1)
  rw [show k + n - 1 + 1 = k + n by omega] at h
  rcases h with h | ⟨h, _⟩ <;> rw [h] <;> decide

/-- The periodic points of period `n` correspond to binary words of length `n`. -/
def perEquiv (n : ℕ) (hn : 1 ≤ n) :
    {x : ℕ → Fin 4 // x ∈ X0 ∧ ∀ k, x (k + n) = x k} ≃ (Fin n → Fin 2) where
  toFun x := fun i => ⟨(x.1 i).val, by
    have := per_small hn x.2.1 x.2.2 i
    omega⟩
  invFun w := ⟨fun k => ⟨(w ⟨k % n, Nat.mod_lt _ (by omega)⟩).val, by omega⟩, by
    refine ⟨?_, ?_⟩
    · simp only [X0, Set.mem_setOf_eq]
      intro i
      have h1 := (w ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩).isLt
      have h2 := (w ⟨i % n, Nat.mod_lt _ (by omega)⟩).isLt
      by_cases h : (w ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩).val = 0
      · left
        exact Fin.ext h
      · right
        refine ⟨Fin.ext ?_, ?_⟩
        · show (w ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩).val = 1
          omega
        · show (w ⟨i % n, Nat.mod_lt _ (by omega)⟩).val ≤ 1
          omega
    · intro k
      apply Fin.ext
      show (w ⟨(k + n) % n, Nat.mod_lt _ (by omega)⟩).val = (w ⟨k % n, Nat.mod_lt _ (by omega)⟩).val
      rw [show (⟨(k + n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k % n, Nat.mod_lt _ (by omega)⟩
        from Fin.ext (Nat.add_mod_right k n)]⟩
  left_inv x := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    show (x.1 (k % n)).val = (x.1 k).val
    rw [← per_mod x.2.2 k]
  right_inv w := by
    funext i
    apply Fin.ext
    show (w ⟨i.val % n, Nat.mod_lt _ (by omega)⟩).val = (w i).val
    rw [show (⟨i.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i
      from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem X0_count (n : ℕ) (hn : 1 ≤ n) : {x ∈ X0 | shift^[n] x = x}.ncard = 2 ^ n := by
  have hset : {x ∈ X0 | shift^[n] x = x} = {x | x ∈ X0 ∧ ∀ k, x (k + n) = x k} := by
    ext x
    simp only [Set.mem_setOf_eq, iter_shift]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun k => congrFun h2 k⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, funext h2⟩
  rw [hset, ← Nat.card_coe_set_eq]
  have hc : Nat.card ↥{x : ℕ → Fin 4 | x ∈ X0 ∧ ∀ k, x (k + n) = x k} =
      Nat.card (Fin n → Fin 2) := Nat.card_congr (perEquiv n hn)
  rw [hc]
  simp

/-- The four preimages of the zero sequence. -/
def pre (c : Fin 4) : ℕ → Fin 4 := fun k => if k = 0 then c else 0

theorem pre_mem (c : Fin 4) : pre c ∈ X0 := by
  simp only [X0, Set.mem_setOf_eq]
  intro i
  left
  simp [pre]

theorem zero_mem : (fun _ => (0 : Fin 4)) ∈ X0 := by
  simp only [X0, Set.mem_setOf_eq]
  intro i
  left
  rfl

theorem shift_pre (c : Fin 4) : shift (pre c) = fun _ => (0 : Fin 4) := by
  funext k
  simp [shift, pre]

end OMA.P481348

open OMA.S_mo_481348 OMA.P481348 in
theorem OMA.solution : type_of% @OMA.S_mo_481348.main := by
  intro H
  obtain ⟨h, hh⟩ := H X0 X0_sft X0_count
  let z : X0 := ⟨fun _ => 0, zero_mem⟩
  let y : Fin 4 → X0 := fun c => ⟨pre c, pre_mem c⟩
  have hy : ∀ c, h z = shift (h (y c)) := fun c => hh (y c) z (shift_pre c).symm
  obtain ⟨c, d, hcd, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun c => h (y c) 0)
    (by simp)
  apply hcd
  have hyy : h (y c) = h (y d) := by
    funext k
    cases k with
    | zero => exact heq
    | succ k =>
      have e1 := congrFun (hy c) k
      have e2 := congrFun (hy d) k
      simp only [shift] at e1 e2
      rw [← e1, ← e2]
  have := congrArg (fun u : X0 => (u : ℕ → Fin 4) 0) (h.injective hyy)
  simpa [y, pre] using this
