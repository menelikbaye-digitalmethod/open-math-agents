import OMAStatements.S_oeis_a089936
import Mathlib

namespace Transfer
variable {C : Type} [Fintype C] (R : C → C → Prop) [DecidableRel R]

def path (g : C) : List C → Prop
  | [] => True
  | x :: xs => R g x ∧ path x xs

instance finLen (n : ℕ) (P : List C → Prop) : Finite {l : List C // l.length = n ∧ P l} := by
  have : Finite {l : List C // l.length = n} := inferInstanceAs (Finite (List.Vector C n))
  exact Finite.of_injective (fun x : {l : List C // l.length = n ∧ P l} =>
    (⟨x.1, x.2.1⟩ : {l : List C // l.length = n})) (fun x y h => by
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h)

noncomputable def count (g : C) (n : ℕ) : ℕ := Nat.card {l : List C // l.length = n ∧ path R g l}

theorem count_succ (g : C) (n : ℕ) :
    count R g (n+1) = ∑ x : {x : C // R g x}, count R x n := by
  classical
  let e : {l : List C // l.length = n+1 ∧ path R g l} ≃
      Σ x : {x : C // R g x}, {l : List C // l.length = n ∧ path R x l} :=
    { toFun := fun z => match z with
        | ⟨[], hl, _⟩ => absurd hl (by simp)
        | ⟨x :: xs, hl, hp⟩ => ⟨⟨x, hp.1⟩, ⟨xs, by simpa using hl, hp.2⟩⟩
      invFun := fun z => ⟨z.1.val :: z.2.val, by simp [z.2.property.1], ⟨z.1.property, z.2.property.2⟩⟩
      left_inv := by rintro ⟨l, hl, hp⟩; cases l with | nil => simp at hl | cons x xs => rfl
      right_inv := by rintro ⟨⟨x,hx⟩, ⟨xs,hl,hp⟩⟩; rfl }
  unfold count
  exact (Nat.card_congr e).trans (Nat.card_sigma)

theorem path_chain (g : C) (l : List C) : path R g l ↔ (g :: l).IsChain R := by
  induction l generalizing g with
  | nil => simp [path]
  | cons x xs ih =>
    cases xs with
    | nil => simp [path]
    | cons y ys =>
      simp only [path, List.isChain_cons_cons]
      exact and_congr_right (fun _ => by simpa only [path, List.isChain_cons_cons] using ih x)

theorem path_ofFn {n : ℕ} (g : C) (f : Fin n → C) :
    path R g (List.ofFn f) ↔
      ∀ i : Fin n, R ((Fin.cons g f : Fin (n+1) → C) i.castSucc) ((Fin.cons g f : Fin (n+1) → C) i.succ) := by
  rw [path_chain, ← List.ofFn_cons, List.isChain_ofFn]
  constructor
  · intro h i
    have h' := h i.val (by omega)
    change R ((Fin.cons g f : Fin (n+1) → C) i.castSucc) ((Fin.cons g f : Fin (n+1) → C) i.succ) at h'
    exact h'
  · intro h i hi
    have h' := h ⟨i, by omega⟩
    change R ((Fin.cons g f : Fin (n+1) → C) ⟨i, by omega⟩) ((Fin.cons g f : Fin (n+1) → C) ⟨i+1, hi⟩) at h'
    exact h'

theorem ofFn_get_vector (l : List C) (hl : l.length = n) :
    List.ofFn ((Equiv.vectorEquivFin C n) ⟨l,hl⟩) = l := by
  have h := congrArg List.Vector.toList (List.Vector.ofFn_get (⟨l,hl⟩ : List.Vector C n))
  rw [List.Vector.toList_ofFn] at h
  exact h

theorem get_ofFn_vector (f : Fin n → C) :
    (Equiv.vectorEquivFin C n) ⟨List.ofFn f, by simp⟩ = f := by
  funext i
  change List.Vector.get (⟨List.ofFn f, by simp⟩ : List.Vector C n) i = f i
  rw [show (⟨List.ofFn f, by simp⟩ : List.Vector C n) = List.Vector.ofFn f from Subtype.ext (List.Vector.toList_ofFn f).symm]
  exact List.Vector.get_ofFn f i

theorem count_ofFn (g : C) (n : ℕ) : count R g n =
    Nat.card {f : Fin n → C // path R g (List.ofFn f)} := by
  let e : {l : List C // l.length = n ∧ path R g l} ≃
      {f : Fin n → C // path R g (List.ofFn f)} :=
    { toFun := fun z => ⟨(Equiv.vectorEquivFin C n) ⟨z.1, z.2.1⟩, by
        simpa only [ofFn_get_vector] using z.2.2⟩
      invFun := fun z => ⟨List.ofFn z.1, by simp, z.2⟩
      left_inv := by intro z; apply Subtype.ext; exact ofFn_get_vector z.1 z.2.1
      right_inv := by intro z; apply Subtype.ext; exact get_ofFn_vector z.1 }
  exact Nat.card_congr e
end Transfer

namespace OMA.S_oeis_a089936
abbrev Col := Fin 5 → Fin 2
def vertical (c : Col) : Prop := ∀ i i' : Fin 5, i.val + 1 = i'.val → ¬ (c i = 0 ∧ c i' = 0)
def trans (c d : Col) : Prop := vertical d ∧ ∀ i, ¬ (c i = 0 ∧ d i = 0)
instance : DecidableRel trans := by unfold trans vertical; infer_instance
def start : Col := fun _ => 1

theorem path_matrix {n : ℕ} (f : Fin n → Col) :
    Transfer.path trans start (List.ofFn f) ↔
      (∀ i : Fin 5, ∀ j j' : Fin n, j.val + 1 = j'.val → ¬ (f j i = 0 ∧ f j' i = 0)) ∧
      (∀ i i' : Fin 5, ∀ j : Fin n, i.val + 1 = i'.val → ¬ (f j i = 0 ∧ f j i' = 0)) := by
  rw [Transfer.path_ofFn]
  constructor
  · intro h
    constructor
    · intro i j j' heq
      have hh := (h j').2 i
      have eqi : j'.castSucc = j.succ := by apply Fin.ext; simpa using heq.symm
      rw [eqi, Fin.cons_succ, Fin.cons_succ] at hh
      exact hh
    · intro i i' j heq
      have hh := (h j).1
      simpa [vertical] using hh i i' heq
  · rintro ⟨hh, hv⟩ i
    refine ⟨?_, ?_⟩
    · simpa [vertical] using fun a b => hv a b i
    · intro k
      by_cases hz : i.val = 0
      · have hi : i.castSucc = (0 : Fin (n+1)) := Fin.ext hz
        simp [hi, start]
      · obtain ⟨j, hj⟩ : ∃ j : Fin n, i.val = j.val + 1 := ⟨⟨i.val-1, by omega⟩, by simp; omega⟩
        have eqi : i.castSucc = j.succ := Fin.ext hj
        rw [eqi, Fin.cons_succ, Fin.cons_succ]
        exact hh k j i hj.symm

theorem count_exact (n : ℕ) : a n = Transfer.count trans start n := by
  classical
  rw [Transfer.count_ofFn]
  unfold a
  rw [← Fintype.card_subtype]
  let T : (Fin 5 → Fin n → Fin 2) ≃ (Fin n → Col) := Equiv.piComm (fun _ _ => Fin 2)
  let e : {M : Fin 5 → Fin n → Fin 2 //
      (∀ i : Fin 5, ∀ j j' : Fin n, j.val + 1 = j'.val → ¬ (M i j = 0 ∧ M i j' = 0)) ∧
      (∀ i i' : Fin 5, ∀ j : Fin n, i.val + 1 = i'.val → ¬ (M i j = 0 ∧ M i' j = 0))} ≃
      {f : Fin n → Col // Transfer.path trans start (List.ofFn f)} :=
    { toFun := fun M => ⟨T M.1, (path_matrix (T M.1)).2 M.2⟩
      invFun := fun f => ⟨T.symm f.1, (path_matrix f.1).1 f.2⟩
      left_inv := by intro M; apply Subtype.ext; exact T.left_inv M.1
      right_inv := by intro f; apply Subtype.ext; exact T.right_inv f.1 }
  simpa only [Nat.card_eq_fintype_card] using Nat.card_congr e

noncomputable def V (n : ℕ) (c : Col) : ℤ := Transfer.count trans c n
noncomputable def step (v : Col → ℤ) (c : Col) : ℤ := ∑ d : Col, if trans c d then v d else 0

theorem V_step (n : ℕ) (c : Col) : V (n+1) c = step (V n) c := by
  classical
  unfold V step
  rw [Transfer.count_succ]
  push_cast
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  simp

theorem V_zero (c : Col) : V 0 c = 1 := by
  classical
  unfold V Transfer.count
  letI : Fintype {l : List Col // l.length = 0 ∧ Transfer.path trans c l} := Fintype.ofFinite _
  letI : Unique {l : List Col // l.length = 0 ∧ Transfer.path trans c l} :=
    ⟨⟨[], by simp [Transfer.path]⟩, fun x => by
      apply Subtype.ext
      have h := x.2.1
      simpa using h⟩
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_unique

def encode (c : Col) : ℕ := ∑ i : Fin 5, if c i = 0 then 2 ^ i.val else 0
def table : List (List ℤ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [13, 8, 10, 5, 9, 6, 6, 3, 10, 6, 8, 4, 6, 4, 4, 2, 8, 5, 6, 3, 6, 4, 4, 2, 5, 3, 4, 2, 3, 2, 2, 1], [99, 70, 75, 46, 74, 55, 50, 31, 75, 52, 59, 36, 50, 37, 34, 21, 70, 50, 52, 32, 55, 41, 37, 23, 46, 32, 36, 22, 31, 23, 21, 13], [827, 559, 641, 373, 602, 430, 416, 244, 641, 425, 514, 298, 416, 296, 289, 169, 559, 382, 425, 248, 430, 308, 296, 174, 373, 248, 298, 173, 244, 174, 169, 99], [6743, 4639, 5163, 3059, 4973, 3607, 3393, 2027, 5163, 3484, 4097, 2418, 3393, 2452, 2327, 1386, 4639, 3225, 3484, 2070, 3607, 2623, 2452, 1468, 3059, 2070, 2418, 1429, 2027, 1468, 1386, 827], [55447, 37869, 42703, 25125, 40637, 29289, 27893, 16545, 42703, 28609, 34056, 19962, 27893, 20029, 19246, 11382, 37869, 26139, 28609, 16879, 29289, 21166, 20029, 11906, 25125, 16879, 19962, 11716, 16545, 11906, 11382, 6743], [454385, 311313, 349017, 205945, 334004, 241387, 228636, 136019, 349017, 234554, 277705, 163242, 228636, 164628, 157324, 93316, 311313, 215546, 234554, 138787, 241387, 174909, 164628, 98150, 205945, 138787, 163242, 96084, 136019, 98150, 93316, 55447], [3729091, 2551382, 2867815, 1690106, 2737404, 1975991, 1876128, 1114715, 2867815, 1924660, 2284244, 1341089, 1876128, 1349269, 1292557, 765698, 2551382, 1764128, 1924660, 1137406, 1975991, 1430124, 1349269, 803402, 1690106, 1137406, 1341089, 788389, 1114715, 803402, 765698, 454385], [30584687, 20938402, 23507968, 13861683, 22465177, 16225007, 15388458, 9148288, 23507968, 15786343, 18715493, 10993868, 15388458, 11072948, 10595983, 6280473, 20938402, 14486369, 15786343, 9334310, 16225007, 11748965, 11072948, 6596906, 13861683, 9334310, 10993868, 6466495, 9148288, 6596906, 6280473, 3729091], [250916131, 171731045, 192906327, 113721241, 184251975, 133040861, 126242171, 75031057, 192906327, 129507584, 153612016, 90213273, 126242171, 90817400, 86947860, 51523089, 171731045, 118781293, 129507584, 76557832, 133040861, 96316116, 90817400, 54092655, 113721241, 76557832, 90213273, 53049864, 75031057, 54092655, 51523089, 30584687], [2058249165, 1408872266, 1582223238, 932846339, 1511599352, 1091579430, 1035573425, 615553503, 1582223238, 1062353923, 1259809327, 739940012, 1035573425, 745061087, 713159514, 422647176, 1408872266, 974592776, 1062353923, 628074433, 1091579430, 790340801, 745061087, 443822458, 932846339, 628074433, 739940012, 435168106, 615553503, 443822458, 422647176, 250916131]]
def W (n : ℕ) (c : Col) : ℤ := (table.getD n []).getD (encode c) 0
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem Wbase : ∀ c : Col, W 0 c = 1 := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem Wsteps : ∀ n < 10, ∀ c : Col, W (n+1) c = step (W n) c := by decide +kernel


theorem VW (n : ℕ) (hn : n ≤ 10) : V n = W n := by
  induction n with
  | zero => funext c; rw [V_zero, Wbase]
  | succ n ih =>
    funext c
    rw [V_step, Wsteps n (by omega) c, ih (by omega)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem Wrel : ∀ c : Col,
    W 10 c - 4 * W 9 c - 36 * W 8 c + 105 * W 6 c - 15 * W 5 c - 64 * W 4 c +
      20 * W 3 c + 4 * W 2 c - W 1 c = 0 := by decide +kernel

noncomputable def rel (n : ℕ) (c : Col) : ℤ :=
    V (n+9) c - 4 * V (n+8) c - 36 * V (n+7) c + 105 * V (n+5) c - 15 * V (n+4) c - 64 * V (n+3) c +
      20 * V (n+2) c + 4 * V (n+1) c - V n c

theorem rel_succ (n : ℕ) (c : Col) : rel (n+1) c = step (rel n) c := by
  classical
  unfold rel
  conv_lhs => simp only [show n+1+9 = (n+9)+1 by omega, show n+1+8 = (n+8)+1 by omega,
    show n+1+7 = (n+7)+1 by omega, show n+1+5 = (n+5)+1 by omega,
    show n+1+4 = (n+4)+1 by omega, show n+1+3 = (n+3)+1 by omega,
    show n+1+2 = (n+2)+1 by omega, show n+1+1 = (n+1)+1 by omega, V_step]
  unfold step
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : trans c d <;> simp [h] <;> ring

theorem rel_zero (n : ℕ) (hn : 1 ≤ n) (c : Col) : rel n c = 0 := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      norm_num only [rel]
      rw [VW 10 (by omega), VW 9 (by omega), VW 8 (by omega), VW 6 (by omega),
        VW 5 (by omega), VW 4 (by omega), VW 3 (by omega), VW 2 (by omega), VW 1 (by omega)]
      exact Wrel c
    · rw [rel_succ]
      unfold step
      apply Finset.sum_eq_zero
      intro d hd
      split_ifs
      · exact ih (by omega) d
      · rfl

theorem Vstart (n : ℕ) : V n start = (a n : ℤ) := by
  unfold V
  rw [count_exact]

def cc (j : ℕ) : ℤ := ([1,-4,-36,0,105,-15,-64,20,4,-1] : List ℤ).getD j 0
def pp (j : ℕ) : ℤ := ([0,13,47,-37,-129,68,49,-23,-3,1] : List ℤ).getD j 0
noncomputable def b (n : ℕ) : ℤ := if n = 0 then 0 else (a n : ℤ)

theorem aval (n : ℕ) (hn : n ≤ 10) : (a n : ℤ) = W n start := by
  rw [← Vstart, VW n hn]

theorem ha1 : (a 1 : ℤ) = 13 := by rw [aval 1 (by omega)]; decide +kernel
theorem ha2 : (a 2 : ℤ) = 99 := by rw [aval 2 (by omega)]; decide +kernel
theorem ha3 : (a 3 : ℤ) = 827 := by rw [aval 3 (by omega)]; decide +kernel
theorem ha4 : (a 4 : ℤ) = 6743 := by rw [aval 4 (by omega)]; decide +kernel
theorem ha5 : (a 5 : ℤ) = 55447 := by rw [aval 5 (by omega)]; decide +kernel
theorem ha6 : (a 6 : ℤ) = 454385 := by rw [aval 6 (by omega)]; decide +kernel
theorem ha7 : (a 7 : ℤ) = 3729091 := by rw [aval 7 (by omega)]; decide +kernel
theorem ha8 : (a 8 : ℤ) = 30584687 := by rw [aval 8 (by omega)]; decide +kernel
theorem ha9 : (a 9 : ℤ) = 250916131 := by rw [aval 9 (by omega)]; decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem hb_all (n : ℕ) :
    ∑ j ∈ Finset.range 10, cc j * (if j ≤ n then b (n-j) else 0) = if n ≤ 9 then pp n else 0 := by
  by_cases hn : n ≤ 9
  · interval_cases n <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, pp, b, List.getD] <;>
      norm_num only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        if_true, if_false, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]
  · rw [if_neg hn]
    have h := rel_zero (n-9) (by omega) start
    simp only [rel, Vstart] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, b, List.getD]
    have h9 : 9 ≤ n := by omega
    simp only [if_pos (by omega : 0 ≤ n), if_pos (by omega : 1 ≤ n),
      if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n),
      if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n),
      if_pos (by omega : 6 ≤ n), if_pos (by omega : 7 ≤ n),
      if_pos (by omega : 8 ≤ n), if_pos h9]
    have hsub : ∀ j ≤ 9, n - j ≠ 0 := by intro j hj; omega
    simp only [if_neg (hsub 0 (by omega)), if_neg (hsub 1 (by omega)), if_neg (hsub 2 (by omega)), if_neg (hsub 3 (by omega)), if_neg (hsub 4 (by omega)), if_neg (hsub 5 (by omega)), if_neg (hsub 6 (by omega)), if_neg (hsub 7 (by omega)), if_neg (hsub 8 (by omega)), if_neg (hsub 9 (by omega))]
    have : n - 9 + 9 = n := by omega
    have h1 : n - 9 + 8 = n - 1 := by omega
    have h2 : n - 9 + 7 = n - 2 := by omega
    have h4 : n - 9 + 5 = n - 4 := by omega
    have h5 : n - 9 + 4 = n - 5 := by omega
    have h6 : n - 9 + 3 = n - 6 := by omega
    have h7 : n - 9 + 2 = n - 7 := by omega
    have h8 : n - 9 + 1 = n - 8 := by omega
    rw [this,h1,h2,h4,h5,h6,h7,h8] at h
    norm_num only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.sub_zero,
      zero_mul, zero_add, add_zero, one_mul, neg_mul]
    linarith

open PowerSeries in
theorem gf_direct (b : ℕ → ℤ) (m q : ℕ) (d p : ℕ → ℤ) (D N : PowerSeries ℤ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j)
    (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) : mk b * D = N := by
  rw [hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have h : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl h, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

open PowerSeries Finset in
theorem main_aux :
    (PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        (1 - 4 * X - 36 * X ^ 2 + 105 * X ^ 4 - 15 * X ^ 5 - 64 * X ^ 6 + 20 * X ^ 7
          + 4 * X ^ 8 - X ^ 9) =
      X * (13 + 47 * X - 37 * X ^ 2 - 129 * X ^ 3 + 68 * X ^ 4 + 49 * X ^ 5 - 23 * X ^ 6
          - 3 * X ^ 7 + X ^ 8) := by
  apply gf_direct b 9 9 cc pp
  · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
  · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
  · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
  · exact hb_all
end OMA.S_oeis_a089936

theorem OMA.solution : type_of% @OMA.S_oeis_a089936.main := OMA.S_oeis_a089936.main_aux