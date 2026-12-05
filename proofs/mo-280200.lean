import OMAStatements.S_mo_280200
import Mathlib

/-!
The free commutative magma on one generator is counted by the Wedderburn-Etherington numbers
1, 1, 1, 2, 3, 6, 11, 23, ... We prove K(1) = 1, K(2) = 1 and K(n) for n <= 8 by choosing a
normal form (order the two factors by an injective code), so that two words are equivalent
exactly when their normal forms agree, and counting normal forms of all words of length n.
At n = 8 the proposed sum is 11 + 6 + 3 + 2 * 2 = 24, while K(8) = 23 (the middle term should be
K(4)(K(4)+1)/2 = 3). Under the strict reading the sum at n = 2 is empty, while K(2) = 1.
-/

namespace Mo280200Proof

open OMA.S_mo_280200

/-- An injective code of words as natural numbers. -/
def encode : FreeMagma Unit → ℕ
  | .of _ => 0
  | .mul x y => Nat.pair (encode x) (encode y) + 1

theorem encode_inj : ∀ a b : FreeMagma Unit, encode a = encode b → a = b
  | .of (), .of (), _ => rfl
  | .of _, .mul _ _, h => by simp [encode] at h
  | .mul _ _, .of _, h => by simp [encode] at h
  | .mul x y, .mul x' y', h => by
    simp only [encode, add_left_inj] at h
    have h1 := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [encode_inj x x' h1.1, encode_inj y y' h1.2]

/-- Ordered product: smaller code first. -/
def ord (a b : FreeMagma Unit) : FreeMagma Unit := if encode a ≤ encode b then a * b else b * a

theorem ord_comm (a b : FreeMagma Unit) : ord a b = ord b a := by
  unfold ord
  by_cases h1 : encode a ≤ encode b <;> by_cases h2 : encode b ≤ encode a <;> simp [h1, h2]
  · rw [encode_inj a b (le_antisymm h1 h2)]
  · omega

/-- The normal form. -/
def nf : FreeMagma Unit → FreeMagma Unit
  | .of u => .of u
  | .mul x y => ord (nf x) (nf y)

theorem nf_mul (x y : FreeMagma Unit) : nf (x * y) = ord (nf x) (nf y) := rfl

/-- Equality of normal forms is a magma congruence. -/
def nfCon : Con (FreeMagma Unit) where
  toSetoid := Setoid.ker nf
  mul' := by
    intro w x y z h1 h2
    show nf (w * y) = nf (x * z)
    rw [nf_mul, nf_mul]
    have e1 : nf w = nf x := h1
    have e2 : nf y = nf z := h2
    rw [e1, e2]

theorem conGen_le_nf : conGen comm ≤ nfCon := by
  refine Con.conGen_le.2 ?_
  rintro a b ⟨x, y, rfl, rfl⟩
  show nf (x * y) = nf (y * x)
  rw [nf_mul, nf_mul, ord_comm]

theorem rel_nf : ∀ x : FreeMagma Unit, (conGen comm) x (nf x)
  | .of _ => (conGen comm).refl _
  | .mul x y => by
    have h1 : (conGen comm) (x * y) (nf x * nf y) := (conGen comm).mul (rel_nf x) (rel_nf y)
    show (conGen comm) (x * y) (ord (nf x) (nf y))
    unfold ord
    split_ifs
    · exact h1
    · exact (conGen comm).trans h1 (ConGen.Rel.of _ _ ⟨nf x, nf y, rfl, rfl⟩)

theorem mk_eq_iff (a b : FreeMagma Unit) :
    ((a : FreeCommMagma) = (b : FreeCommMagma)) ↔ nf a = nf b := by
  rw [Con.eq]
  constructor
  · intro h; exact conGen_le_nf h
  · intro h
    have ha := rel_nf a
    have hb := rel_nf b
    rw [h] at ha
    exact (conGen comm).trans ha ((conGen comm).symm hb)

/-- Table of all words by length: entry `n` lists the words of length `n`. -/
def step (t : List (List (FreeMagma Unit))) : List (FreeMagma Unit) :=
  (List.range t.length).flatMap fun k =>
    (t.getD k []).flatMap fun x => (t.getD (t.length - k) []).map fun y => x * y

def tab : ℕ → List (List (FreeMagma Unit))
  | 0 => [[], [.of ()]]
  | m + 1 => tab m ++ [step (tab m)]

theorem tab_length : ∀ m, (tab m).length = m + 2
  | 0 => rfl
  | m + 1 => by simp [tab, tab_length m]

theorem mem_tab : ∀ m n, n ≤ m + 1 → ∀ x : FreeMagma Unit,
    x ∈ (tab m).getD n [] ↔ x.length = n := by
  intro m
  induction m with
  | zero =>
    intro n hn x
    interval_cases n
    · simp only [tab, List.getD_cons_zero, List.not_mem_nil, false_iff]
      exact (FreeMagma.length_pos x).ne'
    · cases x with
      | of u => simp [tab]
      | mul a b =>
        simp only [tab, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton,
          FreeMagma.length]
        constructor
        · intro h; cases h
        · intro h
          have := FreeMagma.length_pos a
          have := FreeMagma.length_pos b
          change a.length + b.length = 1 at h
          omega
  | succ m ih =>
    intro n hn x
    have hl := tab_length m
    rcases Nat.lt_or_ge n (m + 2) with h | h
    · simp only [tab]
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih n (by omega) x
    · have hn2 : n = m + 2 := by omega
      subst hn2
      simp only [tab]
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, List.getD_cons_zero]
      unfold step
      rw [hl]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨k, hk, a, ha, b, hb, rfl⟩
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [ih 0 (by omega)] at ha
          exact (FreeMagma.length_pos a).ne' ha
        rw [ih k (by omega)] at ha
        rw [ih (m + 2 - k) (by omega)] at hb
        show a.length + b.length = m + 2
        omega
      · intro hx
        cases x with
        | of u =>
          change 1 = m + 2 at hx
          omega
        | mul a b =>
          change a.length + b.length = m + 2 at hx
          have := FreeMagma.length_pos a
          have := FreeMagma.length_pos b
          refine ⟨a.length, by omega, a, (ih _ (by omega) a).2 rfl, b,
            (ih _ (by omega) b).2 (by omega), rfl⟩

def gen (n : ℕ) : List (FreeMagma Unit) := (tab n).getD n []

theorem K_eq (n : ℕ) : K n = ((gen n).map nf).toFinset.card := by
  unfold K
  set L : Set (FreeMagma Unit) := {x | x.length = n}
  have hL : L = ↑(gen n).toFinset := by
    ext x
    simp only [L, Set.mem_setOf_eq, List.coe_toFinset, gen]
    exact (mem_tab n n (by omega) x).symm
  have hS : {q : FreeCommMagma | ∃ x : FreeMagma Unit, x.length = n ∧ (x : FreeCommMagma) = q}
      = (fun x : FreeMagma Unit => (x : FreeCommMagma)) '' (nf '' L) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_image, L]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨nf x, ⟨x, hx, rfl⟩, ?_⟩
      rw [mk_eq_iff]
      exact (conGen_le_nf (rel_nf x)).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [mk_eq_iff]
      exact conGen_le_nf (rel_nf x)
  have hinj : Set.InjOn (fun x : FreeMagma Unit => (x : FreeCommMagma)) (nf '' L) := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    simp only at h
    have ha := conGen_le_nf (rel_nf a)
    have hb := conGen_le_nf (rel_nf b)
    rw [mk_eq_iff] at h
    change nf a = nf (nf a) at ha
    change nf b = nf (nf b) at hb
    rw [← ha, ← hb] at h
    rw [h]
  rw [← Set.coe_setOf, Nat.card_coe_set_eq, hS, Set.ncard_image_of_injOn hinj, hL,
    ← Finset.coe_image, Set.ncard_coe_finset]
  congr 1
  ext y
  simp

theorem K1 : K 1 = 1 := by rw [K_eq]; decide +kernel
theorem K2 : K 2 = 1 := by rw [K_eq]; decide +kernel
theorem K3 : K 3 = 1 := by rw [K_eq]; decide +kernel
theorem K4 : K 4 = 2 := by rw [K_eq]; decide +kernel
theorem K5 : K 5 = 3 := by rw [K_eq]; decide +kernel
theorem K6 : K 6 = 6 := by rw [K_eq]; decide +kernel
theorem K7 : K 7 = 11 := by rw [K_eq]; decide +kernel
theorem K8 : K 8 = 23 := by rw [K_eq]; decide +kernel

theorem solution_main :
    K 1 = 1 ∧
    (¬ ∀ n : ℕ, 1 < n → K n = ∑ k ∈ Finset.Icc 1 (n / 2), K k * K (n - k)) ∧
    (¬ ∀ n : ℕ, 1 < n → K n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k < n),
      K k * K (n - k)) := by
  refine ⟨K1, ?_, ?_⟩
  · intro h
    have h8 := h 8 (by norm_num)
    rw [show Finset.Icc 1 (8 / 2) = {1, 2, 3, 4} from by decide] at h8
    simp [Finset.sum_insert, K1, K2, K3, K4, K5, K6, K7, K8] at h8
  · intro h
    have h2 := h 2 (by norm_num)
    rw [show (Finset.Icc 1 2).filter (fun k => 2 * k < 2) = ∅ from by decide] at h2
    simp [K2] at h2

end Mo280200Proof

theorem OMA.solution : type_of% @OMA.S_mo_280200.main :=
  Mo280200Proof.solution_main
