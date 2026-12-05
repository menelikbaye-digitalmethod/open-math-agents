import OMAStatements.S_mo_119062

namespace MO119062

/-! ### Section 1: Graph, ValidPath, MatchedPair, and Hamiltonian Cycle Bridge -/

private abbrev sqGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => IsSquare ((i : ℕ) + 1 + ((j : ℕ) + 1)))

private def endVal (n : ℕ) : ℕ :=
  match Nat.beq (n % 2) 1 with
  | true => 3
  | false => 8

private lemma head?_append_ne {α : Type*} {l₁ l₂ : List α} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with | nil => exact absurd rfl h | cons _ _ => rfl

private lemma getLast?_append_ne {α : Type*} {l₁ l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  rw [List.getLast?_append]
  cases hl2 : l₂.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl2) h
  | some _ => rfl

private lemma lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : a ≤ b := Nat.le_of_not_lt hle
  have h2 : Nat.ble a b = true := Nat.ble_eq_true_of_le h1
  rw [h2] at h; cases h

private lemma testBit_natShiftLeft (a b k : ℕ) :
    (Nat.shiftLeft a b).testBit k = (decide (b ≤ k) && a.testBit (k - b)) := by
  change (a <<< b).testBit k = _
  exact Nat.testBit_shiftLeft a

private lemma testBit_natLand (a b k : ℕ) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := by
  change (a &&& b).testBit k = _
  exact Nat.testBit_land a b k

private lemma testBit_natLor (a b k : ℕ) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := by
  change (a ||| b).testBit k = _
  exact Nat.testBit_lor a b k

private def IsSqChain : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => IsSquare (a + b) ∧ IsSqChain (b :: t)

private lemma isSqChain_append {l₁ l₂ : List ℕ}
    (h₁ : IsSqChain l₁) (h₂ : IsSqChain l₂)
    (hlink : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → IsSquare (a + b)) :
    IsSqChain (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons y ys => exact ⟨hlink x y rfl rfl, h₂⟩
    | cons y ys =>
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro a b ha hb
      exact hlink a b (by simpa using ha) hb

private lemma isSqChain_reverse {l : List ℕ} (h : IsSqChain l) : IsSqChain l.reverse := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [List.reverse_cons]
      apply isSqChain_append (ih h.2) (by trivial : IsSqChain [x])
      intro a b ha hb
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      have hlast : (y :: ys).reverse.getLast? = some y := by
        simp [List.getLast?_reverse]
      rw [hlast] at ha
      injection ha with hay
      subst hay
      rw [Nat.add_comm]
      exact h.1

private lemma isSqChain_take {l : List ℕ} (h : IsSqChain l) (k : ℕ) : IsSqChain (l.take k) := by
  induction l generalizing k with
  | nil => simp [IsSqChain]
  | cons x xs ih =>
    cases k with
    | zero => trivial
    | succ k' =>
      cases xs with
      | nil => simp [IsSqChain]
      | cons y ys =>
        cases k' with
        | zero => trivial
        | succ k'' => exact ⟨h.1, ih h.2 (k'' + 1)⟩

private lemma isSqChain_drop {l : List ℕ} (h : IsSqChain l) (k : ℕ) : IsSqChain (l.drop k) := by
  induction l generalizing k with
  | nil => simp [IsSqChain]
  | cons x xs ih =>
    cases k with
    | zero => exact h
    | succ k' =>
      cases xs with
      | nil => simp [IsSqChain]
      | cons y ys => exact ih h.2 k'

private structure ValidPath (n u v : ℕ) (l : List ℕ) : Prop where
  nodup : l.Nodup
  mem_iff : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n
  head_eq : l.head? = some u
  last_eq : l.getLast? = some v
  chain : IsSqChain l

private lemma validPath_length {n u v : ℕ} {l : List ℕ} (h : ValidPath n u v l) :
    l.length = n := by
  have hperm : l.Perm (List.range' 1 n) := by
    rw [List.perm_ext_iff_of_nodup h.nodup List.nodup_range']
    intro x
    rw [h.mem_iff, List.mem_range'_1]
    omega
  simpa using hperm.length_eq

private def EvenIdx (l : List ℕ) (x : ℕ) : Prop :=
  ∃ i : ℕ, l[i]? = some x ∧ i % 2 = 0

private def MatchedPair (n : ℕ) : Prop :=
  ∃ P₀ P₁ : List ℕ,
    ValidPath n 1 (endVal n) P₀ ∧
    ValidPath (n + 1) 1 (endVal (n + 1)) P₁ ∧
    ∀ x, 1 ≤ x → x ≤ n → (EvenIdx P₀ x ↔ EvenIdx P₁ x)

private lemma walkOfList_exists {n : ℕ} :
    ∀ (xs : List (Fin n)) (u : Fin n),
      xs.head? = some u →
      xs.Nodup →
      IsSqChain (xs.map (fun a : Fin n => (a : ℕ) + 1)) →
      ∃ v : Fin n, xs.getLast? = some v ∧ ∃ p : (sqGraph n).Walk u v, p.support = xs
  | [], _, h, _, _ => by simp at h
  | [a], u, hu, _, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    exact ⟨a, rfl, .nil, rfl⟩
  | a :: b :: rest, u, hu, hnd, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.nodup_cons] at hnd
    have hab_ne : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
    simp only [List.map_cons, IsSqChain] at hch
    have hadj : (sqGraph n).Adj a b := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hab_ne, Or.inl hch.1⟩
    obtain ⟨v, hv, q, hq⟩ := walkOfList_exists (b :: rest) b rfl hnd.2 hch.2
    refine ⟨v, ?_, .cons hadj q, ?_⟩
    · simpa using hv
    · simp [hq]

private lemma isPath_ne_and_not_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    v ≠ u ∧ s(v, u) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | cons h1 q1 =>
    cases q1 with
    | nil => simp at hlen
    | cons h2 q2 =>
      rename_i w z
      have hnd : (u :: w :: q2.support).Nodup := hp.support_nodup
      rw [List.nodup_cons] at hnd
      have hv_q2 : v ∈ q2.support := q2.end_mem_support
      have hvu_ne : v ≠ u := fun h => hnd.1 (List.mem_cons_of_mem w (h ▸ hv_q2))
      refine ⟨hvu_ne, ?_⟩
      intro hmem
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem1
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1', _⟩ | ⟨hvw, _⟩
        · exact hvu_ne h1'
        · rw [List.nodup_cons] at hnd
          exact hnd.2.1 (hvw ▸ hv_q2)
      · have hu_in : u ∈ (SimpleGraph.Walk.cons h2 q2).support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hmem1
        exact hnd.1 hu_in

private lemma validPath_to_isHamiltonian {n u v : ℕ} {l : List ℕ}
    (hn : 3 ≤ n) (hp : ValidPath n u v l) (hclose : IsSquare (v + u)) :
    (sqGraph n).IsHamiltonian := by
  intro _
  have hlen : l.length = n := validPath_length hp
  let f : (x : ℕ) → x ∈ l → Fin n := fun x hx =>
    ⟨x - 1, by have := (hp.mem_iff x).mp hx; omega⟩
  let xs : List (Fin n) := l.pmap f (fun _ hx => hx)
  have hxs_len : xs.length = n := by simpa [xs] using hlen
  have hxs_map : xs.map (fun a : Fin n => (a : ℕ) + 1) = l := by
    have h1 : ∀ (m : List ℕ) (hm : ∀ x ∈ m, x ∈ l),
        (m.pmap f hm).map (fun a : Fin n => (a : ℕ) + 1) = m := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons x t ih =>
        intro hm
        have hx := (hp.mem_iff x).mp (hm x List.mem_cons_self)
        simp only [List.pmap, List.map_cons, f, Nat.sub_add_cancel hx.1]
        congr 1
        exact ih (fun y hy => hm y (List.mem_cons_of_mem x hy))
    exact h1 l (fun _ hx => hx)
  have hxs_nd : xs.Nodup := by
    have := hp.nodup
    rw [← hxs_map] at this
    exact List.Nodup.of_map _ this
  have hu_mem : u ∈ l := List.mem_of_head? hp.head_eq
  have hv_mem : v ∈ l := List.mem_of_getLast? hp.last_eq
  let u' : Fin n := f u hu_mem
  let v' : Fin n := f v hv_mem
  have hxs_head : xs.head? = some u' := by
    cases l with
    | nil => simp at hlen; omega
    | cons a t =>
      have ha : a = u := by simpa using hp.head_eq
      subst ha
      rfl
  have hxs_last : xs.getLast? = some v' := by
    have hget : (xs.map (fun a : Fin n => (a : ℕ) + 1)).getLast? = some v := by
      rw [hxs_map]; exact hp.last_eq
    rw [List.getLast?_map] at hget
    cases hxl : xs.getLast? with
    | none => rw [hxl] at hget; simp at hget
    | some w =>
      rw [hxl] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      congr 1
      apply Fin.ext
      have hv1 := (hp.mem_iff v).mp hv_mem
      dsimp [v', f]
      omega
  have hch_xs : IsSqChain (xs.map (fun a : Fin n => (a : ℕ) + 1)) := by
    rw [hxs_map]; exact hp.chain
  obtain ⟨v'', hv'', q, hq_sup⟩ := walkOfList_exists xs u' hxs_head hxs_nd hch_xs
  have hv_eq : v'' = v' := Option.some.inj (hv''.symm.trans hxs_last)
  subst hv_eq
  have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq_sup ▸ hxs_nd)
  have hq_len : q.length = n - 1 := by
    have hs := q.length_support
    rw [hq_sup, hxs_len] at hs
    omega
  obtain ⟨hvu_ne, hnot_mem⟩ := isPath_ne_and_not_mem_edges hq_path (by omega)
  have hvu_adj : (sqGraph n).Adj v' u' := by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hvu_ne, Or.inl ?_⟩
    have hu1 := (hp.mem_iff u).mp hu_mem
    have hv1 := (hp.mem_iff v).mp hv_mem
    dsimp [u', v', f]
    rw [Nat.sub_add_cancel hv1.1, Nat.sub_add_cancel hu1.1]
    exact hclose
  let cyc : (sqGraph n).Walk v' v' := .cons hvu_adj q
  refine ⟨v', cyc, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨(SimpleGraph.Walk.cons_isCycle_iff q hvu_adj).mpr ⟨hq_path, hnot_mem⟩, ?_⟩
  simp [cyc, hq_len]
  omega

/-! ### Section 2: Fast Kernel Primitives, Bitmasks, and Unpackers -/

private def sqrt6 (x : ℕ) : ℕ :=
  let r := match Nat.ble 1024 x with | true => 32 | false => 0
  let r := let t := r + 16; match Nat.ble (t * t) x with | true => t | false => r
  let r := let t := r + 8;  match Nat.ble (t * t) x with | true => t | false => r
  let r := let t := r + 4;  match Nat.ble (t * t) x with | true => t | false => r
  let r := let t := r + 2;  match Nat.ble (t * t) x with | true => t | false => r
  let r := let t := r + 1;  match Nat.ble (t * t) x with | true => t | false => r
  r

private def isSq6 (x : ℕ) : Bool :=
  let s := sqrt6 x
  Nat.beq (s * s) x

private lemma isSq6_sound {x : ℕ} (h : isSq6 x = true) : IsSquare x :=
  ⟨sqrt6 x, (Nat.eq_of_beq_eq_true h).symm⟩

private def unpackBits (bits mask : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, w =>
    match Nat.beq w 0 with
    | true => []
    | false => Nat.land w mask :: unpackBits bits mask fuel (Nat.shiftRight w bits)

private def unpack8 (fuel w : ℕ) : List ℕ := unpackBits 8 255 fuel w
private def unpack12 (fuel w : ℕ) : List ℕ := unpackBits 12 4095 fuel w
private def unpack12List (ws : List ℕ) : List ℕ := ws.flatMap (unpack12 36)

private def maskBits : List ℕ → ℕ → Option ℕ
  | [], m => some m
  | x :: xs, m =>
    let bit := Nat.shiftLeft 1 x
    match Nat.beq (Nat.land m bit) 0 with
    | false => none
    | true => maskBits xs (Nat.lor m bit)

private lemma testBit_one_shiftLeft (x k : ℕ) :
    (Nat.shiftLeft 1 x).testBit k = decide (k = x) := by
  rw [testBit_natShiftLeft]
  by_cases hkx : x ≤ k
  · simp only [hkx, decide_true, Bool.true_and]
    cases h : k - x with
    | zero =>
      have : k = x := by omega
      subst this; simp
    | succ d =>
      have : k ≠ x := by omega
      simp [this, Nat.testBit_succ]
  · have : k ≠ x := by omega
    simp [hkx, this]

private lemma land_one_shiftLeft_eq_zero_iff (m x : ℕ) :
    Nat.land m (Nat.shiftLeft 1 x) = 0 ↔ m.testBit x = false := by
  constructor
  · intro h
    have ht := congrArg (fun n => n.testBit x) h
    rw [testBit_natLand, testBit_one_shiftLeft] at ht
    simpa using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_natLand, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hkx : k = x
    · subst hkx; simp [h]
    · simp [hkx]

private lemma maskBits_spec :
    ∀ (l : List ℕ) (m m' : ℕ),
      maskBits l m = some m' →
      (∀ x ∈ l, m.testBit x = false) ∧ l.Nodup ∧
      (∀ k, m'.testBit k = (m.testBit k || decide (k ∈ l)))
  | [], m, m', h => by
    simp only [maskBits, Option.some.injEq] at h
    subst h
    refine ⟨by simp, List.nodup_nil, fun k => by simp⟩
  | x :: xs, m, m', h => by
    simp only [maskBits] at h
    cases hchk : Nat.beq (Nat.land m (Nat.shiftLeft 1 x)) 0
    · rw [hchk] at h; cases h
    · rw [hchk] at h
      have h0 : Nat.land m (Nat.shiftLeft 1 x) = 0 := Nat.eq_of_beq_eq_true hchk
      have hmx : m.testBit x = false := (land_one_shiftLeft_eq_zero_iff m x).mp h0
      obtain ⟨hxs_m, hxs_nd, hxs_tb⟩ := maskBits_spec xs (Nat.lor m (Nat.shiftLeft 1 x)) m' h
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact hmx
        · have hy2 := hxs_m y hyt
          rw [testBit_natLor] at hy2
          exact (Bool.or_eq_false_iff.mp hy2).1
      · rw [List.nodup_cons]
        refine ⟨fun hxin => ?_, hxs_nd⟩
        have := hxs_m x hxin
        rw [testBit_natLor, testBit_one_shiftLeft] at this
        simp at this
      · intro k
        rw [hxs_tb k, testBit_natLor, testBit_one_shiftLeft]
        by_cases hkx : k = x
        · subst hkx; simp
        · simp [hkx]

private lemma testBit_rangeMask (a b k : ℕ) (hab : a ≤ b) :
    (Nat.shiftLeft 1 b - Nat.shiftLeft 1 a).testBit k = decide (a ≤ k ∧ k < b) := by
  have hpow : ∀ t, Nat.shiftLeft 1 t = 2 ^ t := fun t => by
    change 1 <<< t = 2 ^ t; simp [Nat.shiftLeft_eq]
  rw [hpow b, hpow a]
  have hdiv : 2 ^ b - 2 ^ a = (2 ^ (b - a) - 1) * 2 ^ a := by
    have : 2 ^ (b - a) * 2 ^ a = 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel hab]
    rw [Nat.sub_mul, Nat.one_mul, this]
  rw [hdiv, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hka : a ≤ k
  · simp only [hka, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hkb : k < b
    · have : k - a < b - a := by omega
      simp [hkb, this]
    · have : ¬ (k - a < b - a) := by omega
      simp [hkb, this]
  · simp [hka]

private lemma maskBits_exact_Icc {l : List ℕ} {n : ℕ}
    (h : maskBits l 0 = some (Nat.shiftLeft 1 (n + 1) - 2)) :
    l.Nodup ∧ ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n := by
  obtain ⟨_, hnd, htb⟩ := maskBits_spec l 0 _ h
  refine ⟨hnd, fun x => ?_⟩
  have hx := htb x
  rw [Nat.zero_testBit, Bool.false_or] at hx
  have h2 : (2 : ℕ) = Nat.shiftLeft 1 1 := rfl
  rw [h2, testBit_rangeMask 1 (n + 1) x (by omega)] at hx
  constructor
  · intro hm
    have : decide (1 ≤ x ∧ x < n + 1) = true := by rw [hx]; simpa using hm
    have := of_decide_eq_true this
    omega
  · intro ⟨h1, h2⟩
    have : decide (x ∈ l) = true := by
      rw [← hx]; exact decide_eq_true (by omega)
    exact of_decide_eq_true this

private def checkSqChain : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t =>
    match isSq6 (a + b) with
    | false => false
    | true => checkSqChain (b :: t)

private lemma checkSqChain_sound : ∀ {l : List ℕ}, checkSqChain l = true → IsSqChain l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, h => by
    simp only [checkSqChain] at h
    cases h1 : isSq6 (a + b)
    · rw [h1] at h; cases h
    · rw [h1] at h
      exact ⟨isSq6_sound h1, checkSqChain_sound h⟩

private def checkValidPath (n u v : ℕ) (l : List ℕ) : Bool :=
  match l.head?, l.getLast? with
  | some hu, some hv =>
    match Nat.beq hu u, Nat.beq hv v, checkSqChain l with
    | true, true, true =>
      match maskBits l 0 with
      | some m => Nat.beq m (Nat.shiftLeft 1 (n + 1) - 2)
      | none => false
    | _, _, _ => false
  | _, _ => false

private lemma checkValidPath_sound {n u v : ℕ} {l : List ℕ}
    (h : checkValidPath n u v l = true) : ValidPath n u v l := by
  simp only [checkValidPath] at h
  cases hh : l.head? <;> rw [hh] at h
  · cases h
  cases hl : l.getLast? <;> rw [hl] at h
  · cases h
  dsimp only at h
  rename_i hu hv
  cases hbu : Nat.beq hu u <;> rw [hbu] at h
  · cases h
  cases hbv : Nat.beq hv v <;> rw [hbv] at h
  · cases h
  cases hch : checkSqChain l <;> rw [hch] at h
  · cases h
  dsimp only at h
  cases hm : maskBits l 0 <;> rw [hm] at h
  · cases h
  dsimp only at h
  rename_i m
  have hmeq : m = Nat.shiftLeft 1 (n + 1) - 2 := Nat.eq_of_beq_eq_true h
  subst hmeq
  obtain ⟨hnd, hmem⟩ := maskBits_exact_Icc hm
  exact {
    nodup := hnd
    mem_iff := hmem
    head_eq := by rw [hh, Nat.eq_of_beq_eq_true hbu]
    last_eq := by rw [hl, Nat.eq_of_beq_eq_true hbv]
    chain := checkSqChain_sound hch
  }

private def evenMask : List ℕ → Bool → ℕ → ℕ
  | [], _, acc => acc
  | x :: xs, true, acc => evenMask xs false (Nat.lor acc (Nat.shiftLeft 1 x))
  | _ :: xs, false, acc => evenMask xs true acc

private lemma evenMask_testBit :
    ∀ (l : List ℕ) (ev : Bool) (acc k : ℕ),
      (evenMask l ev acc).testBit k = true ↔
      (acc.testBit k = true ∨ ∃ i : ℕ, l[i]? = some k ∧ (i % 2 = 0) = (ev = true))
  | [], ev, acc, k => by simp [evenMask]
  | x :: xs, true, acc, k => by
    simp only [evenMask]
    rw [evenMask_testBit xs false _ k, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((hacc | rfl) | ⟨i, hi, hp⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨0, rfl, by simp⟩
      · exact Or.inr ⟨i + 1, by simpa using hi, by simp at hp ⊢; omega⟩
    · rintro (hacc | ⟨i, hi, hp⟩)
      · exact Or.inl (Or.inl hacc)
      · cases i with
        | zero => simp at hi; exact Or.inl (Or.inr hi.symm)
        | succ i' => exact Or.inr ⟨i', by simpa using hi, by simp at hp ⊢; omega⟩
  | x :: xs, false, acc, k => by
    simp only [evenMask]
    rw [evenMask_testBit xs true acc k]
    constructor
    · rintro (hacc | ⟨i, hi, hp⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨i + 1, by simpa using hi, by simp at hp ⊢; omega⟩
    · rintro (hacc | ⟨i, hi, hp⟩)
      · exact Or.inl hacc
      · cases i with
        | zero => simp at hp
        | succ i' => exact Or.inr ⟨i', by simpa using hi, by simp at hp ⊢; omega⟩

private lemma evenMask_spec {l : List ℕ} {x : ℕ} :
    (evenMask l true 0).testBit x = true ↔ EvenIdx l x := by
  rw [evenMask_testBit l true 0 x]
  simp [EvenIdx]

private def checkMatchedPairPacked (n w0 w1 : ℕ) : Bool :=
  let P0 := unpack8 (n + 2) w0
  let P1 := unpack8 (n + 3) w1
  match checkValidPath n 1 (endVal n) P0, checkValidPath (n + 1) 1 (endVal (n + 1)) P1 with
  | true, true =>
    let maskN := Nat.shiftLeft 1 (n + 1) - 2
    Nat.beq (evenMask P0 true 0) (Nat.land (evenMask P1 true 0) maskN)
  | _, _ => false

private lemma checkMatchedPairPacked_sound {n w0 w1 : ℕ}
    (h : checkMatchedPairPacked n w0 w1 = true) : MatchedPair n := by
  simp only [checkMatchedPairPacked] at h
  cases h0 : checkValidPath n 1 (endVal n) (unpack8 (n + 2) w0) <;> rw [h0] at h
  · cases h
  cases h1 : checkValidPath (n + 1) 1 (endVal (n + 1)) (unpack8 (n + 3) w1) <;> rw [h1] at h
  · cases h
  dsimp only at h
  have heq := Nat.eq_of_beq_eq_true h
  refine ⟨unpack8 (n + 2) w0, unpack8 (n + 3) w1, checkValidPath_sound h0, checkValidPath_sound h1, ?_⟩
  intro x hx1 hxn
  rw [← evenMask_spec, ← evenMask_spec, heq, testBit_natLand]
  have h2 : (2 : ℕ) = Nat.shiftLeft 1 1 := rfl
  rw [h2, testBit_rangeMask 1 (n + 1) x (by omega)]
  have hx : 1 ≤ x ∧ x < n + 1 := by omega
  simp [hx]

private def checkSmallCyclePacked (n w : ℕ) : Bool :=
  let l := unpack8 (n + 2) w
  match l.head?, l.getLast? with
  | some u, some v =>
    match checkValidPath n u v l with
    | true => isSq6 (v + u)
    | false => false
  | _, _ => false

private lemma checkSmallCyclePacked_sound {n w : ℕ} (hn : 3 ≤ n)
    (h : checkSmallCyclePacked n w = true) : (sqGraph n).IsHamiltonian := by
  simp only [checkSmallCyclePacked] at h
  cases hh : (unpack8 (n + 2) w).head? <;> rw [hh] at h
  · cases h
  cases hl : (unpack8 (n + 2) w).getLast? <;> rw [hl] at h
  · cases h
  dsimp only at h
  rename_i u v
  cases hv : checkValidPath n u v (unpack8 (n + 2) w) <;> rw [hv] at h
  · cases h
  dsimp only at h
  exact validPath_to_isHamiltonian hn (checkValidPath_sound hv) (isSq6_sound h)

private lemma getElem?_eq_unique {α : Type*} {l : List α} (hnd : l.Nodup) {i j : ℕ} {x : α}
    (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  have hi_lt : i < l.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
  have hj_lt : j < l.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
  rw [List.getElem?_eq_getElem hi_lt] at hi
  rw [List.getElem?_eq_getElem hj_lt] at hj
  injection hi with hi'; injection hj with hj'
  exact (List.Nodup.getElem_inj_iff hnd).mp (hi'.trans hj'.symm)

private lemma evenIdx_iff_of_getElem? {l : List ℕ} (hnd : l.Nodup) {i x : ℕ}
    (hi : l[i]? = some x) : EvenIdx l x ↔ i % 2 = 0 := by
  constructor
  · rintro ⟨j, hj, hjp⟩; have := getElem?_eq_unique hnd hi hj; omega
  · intro hp; exact ⟨i, hi, hp⟩

/-! ### Section 3: Verified AVL Lazy-Reverse Rope Engine -/

private inductive Rope where
  | leaf (v : ℕ) : Rope
  | node (sz ht first last : ℕ) (rev : Bool) (l r : Rope) : Rope

private def Rope.sz : Rope → ℕ
  | .leaf _ => 1
  | .node s _ _ _ _ _ _ => s

private def Rope.ht : Rope → ℕ
  | .leaf _ => 1
  | .node _ h _ _ _ _ _ => h

private def Rope.first : Rope → ℕ
  | .leaf v => v
  | .node _ _ f _ _ _ _ => f

private def Rope.last : Rope → ℕ
  | .leaf v => v
  | .node _ _ _ e _ _ _ => e

private def Rope.rev : Rope → Rope
  | .leaf v => .leaf v
  | .node s h f e b l r => .node s h e f (!b) l r

private def natMax (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

private def Rope.mk (l r : Rope) : Rope :=
  .node (l.sz + r.sz) (natMax l.ht r.ht + 1) l.first r.last false l r

private def Rope.balL (l r : Rope) : Rope :=
  match l with
  | .leaf _ => .mk l r
  | .node _ hl _ _ bl ll lr =>
    match Nat.ble (r.ht + 2) hl with
    | false => .mk l r
    | true =>
      let (a, b) := match bl with | false => (ll, lr) | true => (lr.rev, ll.rev)
      match Nat.ble b.ht a.ht with
      | true => .mk a (.mk b r)
      | false =>
        match b with
        | .leaf _ => .mk a (.mk b r)
        | .node _ _ _ _ bb bll blr =>
          let (ba, bc) := match bb with | false => (bll, blr) | true => (blr.rev, bll.rev)
          .mk (.mk a ba) (.mk bc r)

private def Rope.balR (l r : Rope) : Rope :=
  match r with
  | .leaf _ => .mk l r
  | .node _ hr _ _ br rl rr =>
    match Nat.ble (l.ht + 2) hr with
    | false => .mk l r
    | true =>
      let (a, b) := match br with | false => (rl, rr) | true => (rr.rev, rl.rev)
      match Nat.ble a.ht b.ht with
      | true => .mk (.mk l a) b
      | false =>
        match a with
        | .leaf _ => .mk (.mk l a) b
        | .node _ _ _ _ ba all alr =>
          let (aa, ab) := match ba with | false => (all, alr) | true => (alr.rev, all.rev)
          .mk (.mk l aa) (.mk ab b)

private def Rope.joinAux : ℕ → Rope → Rope → Rope
  | 0, l, r => .mk l r
  | fuel + 1, l, r =>
    match Nat.ble (r.ht + 2) l.ht with
    | true =>
      match l with
      | .leaf _ => .mk l r
      | .node _ _ _ _ false ll lr => balR ll (joinAux fuel lr r)
      | .node _ _ _ _ true ll lr => balR lr.rev (joinAux fuel ll.rev r)
    | false =>
      match Nat.ble (l.ht + 2) r.ht with
      | true =>
        match r with
        | .leaf _ => .mk l r
        | .node _ _ _ _ false rl rr => balL (joinAux fuel l rl) rr
        | .node _ _ _ _ true rl rr => balL (joinAux fuel l rr.rev) rl.rev
      | false => .mk l r

private def Rope.join (l r : Rope) : Rope := Rope.joinAux 32 l r

private def Rope.splitAux : Rope → Bool → ℕ → Rope × Rope
  | .leaf v, _, _ => (.leaf v, .leaf v)
  | .node _ _ _ _ b l r, flip, k =>
    match b, flip with
    | false, false | true, true =>
      let ls := l.sz
      match Nat.ble ls k with
      | false =>
        let p := l.splitAux false k
        (p.1, p.2.join r)
      | true =>
        match Nat.beq k ls with
        | true => (l, r)
        | false =>
          let p := r.splitAux false (k - ls)
          (l.join p.1, p.2)
    | false, true | true, false =>
      let rs := r.sz
      match Nat.ble rs k with
      | false =>
        let p := r.splitAux true k
        (p.1, p.2.join l.rev)
      | true =>
        match Nat.beq k rs with
        | true => (r.rev, l.rev)
        | false =>
          let p := l.splitAux true (k - rs)
          (r.rev.join p.1, p.2)

private def Rope.toList : Rope → List ℕ
  | .leaf v => [v]
  | .node _ _ _ _ false l r => l.toList ++ r.toList
  | .node _ _ _ _ true l r => (l.toList ++ r.toList).reverse

private def Rope.WF : Rope → Prop
  | .leaf _ => True
  | .node s _ f e b l r =>
    l.WF ∧ r.WF ∧
    s = l.toList.length + r.toList.length ∧
    (match b with
     | false => f = l.first ∧ e = r.last
     | true => f = r.last ∧ e = l.first)

private lemma Rope.toList_ne_nil : ∀ t : Rope, t.toList ≠ []
  | .leaf _ => by simp [Rope.toList]
  | .node _ _ _ _ false l _ => by simp [Rope.toList, Rope.toList_ne_nil l]
  | .node _ _ _ _ true l _ => by simp [Rope.toList, Rope.toList_ne_nil l]

private lemma Rope.toList_rev : ∀ t : Rope, t.rev.toList = t.toList.reverse
  | .leaf _ => rfl
  | .node _ _ _ _ false _ _ => rfl
  | .node _ _ _ _ true _ _ => by simp [Rope.rev, Rope.toList]

private lemma Rope.wf_rev {t : Rope} (h : t.WF) : t.rev.WF := by
  cases t with
  | leaf _ => trivial
  | node s ht f e b l r =>
    cases b <;> exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

private lemma Rope.sz_eq : ∀ {t : Rope}, t.WF → t.sz = t.toList.length
  | .leaf _, _ => rfl
  | .node _ _ _ _ false _ _, h => by simp [Rope.sz, Rope.toList, h.2.2.1]
  | .node _ _ _ _ true _ _, h => by simp [Rope.sz, Rope.toList, h.2.2.1]; omega

private lemma Rope.head?_last?_eq :
    ∀ {t : Rope}, t.WF → t.toList.head? = some t.first ∧ t.toList.getLast? = some t.last
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .node _ _ _ _ b l r, h => by
    obtain ⟨hl_h, hl_l⟩ := Rope.head?_last?_eq h.1
    obtain ⟨hr_h, hr_l⟩ := Rope.head?_last?_eq h.2.1
    have hne_l : l.toList ≠ [] := Rope.toList_ne_nil l
    have hne_r : r.toList ≠ [] := Rope.toList_ne_nil r
    cases b with
    | false =>
      obtain ⟨hf, he⟩ := h.2.2.2
      simp only [Rope.toList, Rope.first, Rope.last, hf, he]
      rw [head?_append_ne hne_l, getLast?_append_ne hne_r]
      exact ⟨hl_h, hr_l⟩
    | true =>
      obtain ⟨hf, he⟩ := h.2.2.2
      simp only [Rope.toList, Rope.first, Rope.last, hf, he]
      rw [List.head?_reverse, List.getLast?_reverse,
          getLast?_append_ne hne_r, head?_append_ne hne_l]
      exact ⟨hr_l, hl_h⟩

private lemma Rope.mk_spec {l r : Rope} (hl : l.WF) (hr : r.WF) :
    (Rope.mk l r).WF ∧ (Rope.mk l r).toList = l.toList ++ r.toList := by
  refine ⟨⟨hl, hr, ?_, rfl, rfl⟩, rfl⟩
  rw [Rope.sz_eq hl, Rope.sz_eq hr]

private lemma Rope.balL_spec {l r : Rope} (hl : l.WF) (hr : r.WF) :
    (Rope.balL l r).WF ∧ (Rope.balL l r).toList = l.toList ++ r.toList := by
  cases l with
  | leaf _ => exact Rope.mk_spec hl hr
  | node sl hl' fl el bl ll lr =>
    simp only [Rope.balL]
    cases Nat.ble (r.ht + 2) hl'
    · exact Rope.mk_spec hl hr
    · obtain ⟨hll, hlr, _, _⟩ := hl
      have hab : ∀ (a b : Rope), a.WF → b.WF → a.toList ++ b.toList = (Rope.node sl hl' fl el bl ll lr).toList →
          (match Nat.ble b.ht a.ht with
           | true => Rope.mk a (Rope.mk b r)
           | false =>
             match b with
             | .leaf _ => Rope.mk a (Rope.mk b r)
             | .node _ _ _ _ bb bll blr =>
               let (ba, bc) := match bb with | false => (bll, blr) | true => (blr.rev, bll.rev)
               Rope.mk (Rope.mk a ba) (Rope.mk bc r)).WF ∧
          (match Nat.ble b.ht a.ht with
           | true => Rope.mk a (Rope.mk b r)
           | false =>
             match b with
             | .leaf _ => Rope.mk a (Rope.mk b r)
             | .node _ _ _ _ bb bll blr =>
               let (ba, bc) := match bb with | false => (bll, blr) | true => (blr.rev, bll.rev)
               Rope.mk (Rope.mk a ba) (Rope.mk bc r)).toList =
            (Rope.node sl hl' fl el bl ll lr).toList ++ r.toList := by
        intro a b ha hb hlist
        cases Nat.ble b.ht a.ht
        · cases b with
          | leaf _ =>
            obtain ⟨h1, l1⟩ := Rope.mk_spec hb hr
            obtain ⟨h2, l2⟩ := Rope.mk_spec ha h1
            exact ⟨h2, by rw [l2, l1, ← List.append_assoc, hlist]⟩
          | node _ _ _ _ bb bll blr =>
            obtain ⟨hbll, hblr, _, _⟩ := hb
            cases bb with
            | false =>
              obtain ⟨h1, l1⟩ := Rope.mk_spec ha hbll
              obtain ⟨h2, l2⟩ := Rope.mk_spec hblr hr
              obtain ⟨h3, l3⟩ := Rope.mk_spec h1 h2
              exact ⟨h3, by rw [l3, l1, l2, ← hlist]; simp [Rope.toList, List.append_assoc]⟩
            | true =>
              obtain ⟨h1, l1⟩ := Rope.mk_spec ha (Rope.wf_rev hblr)
              obtain ⟨h2, l2⟩ := Rope.mk_spec (Rope.wf_rev hbll) hr
              obtain ⟨h3, l3⟩ := Rope.mk_spec h1 h2
              exact ⟨h3, by rw [l3, l1, l2, Rope.toList_rev, Rope.toList_rev, ← hlist]; simp [Rope.toList, List.append_assoc]⟩
        · obtain ⟨h1, l1⟩ := Rope.mk_spec hb hr
          obtain ⟨h2, l2⟩ := Rope.mk_spec ha h1
          exact ⟨h2, by rw [l2, l1, ← List.append_assoc, hlist]⟩
      cases bl with
      | false => exact hab ll lr hll hlr rfl
      | true =>
        exact hab lr.rev ll.rev (Rope.wf_rev hlr) (Rope.wf_rev hll)
          (by simp [Rope.toList_rev, Rope.toList])

private lemma Rope.balR_spec {l r : Rope} (hl : l.WF) (hr : r.WF) :
    (Rope.balR l r).WF ∧ (Rope.balR l r).toList = l.toList ++ r.toList := by
  cases r with
  | leaf _ => exact Rope.mk_spec hl hr
  | node sr hr' fr er br rl rr =>
    simp only [Rope.balR]
    cases Nat.ble (l.ht + 2) hr'
    · exact Rope.mk_spec hl hr
    · obtain ⟨hrl, hrr, _, _⟩ := hr
      have hab : ∀ (a b : Rope), a.WF → b.WF → a.toList ++ b.toList = (Rope.node sr hr' fr er br rl rr).toList →
          (match Nat.ble a.ht b.ht with
           | true => Rope.mk (Rope.mk l a) b
           | false =>
             match a with
             | .leaf _ => Rope.mk (Rope.mk l a) b
             | .node _ _ _ _ ba all alr =>
               let (aa, ab) := match ba with | false => (all, alr) | true => (alr.rev, all.rev)
               Rope.mk (Rope.mk l aa) (Rope.mk ab b)).WF ∧
          (match Nat.ble a.ht b.ht with
           | true => Rope.mk (Rope.mk l a) b
           | false =>
             match a with
             | .leaf _ => Rope.mk (Rope.mk l a) b
             | .node _ _ _ _ ba all alr =>
               let (aa, ab) := match ba with | false => (all, alr) | true => (alr.rev, all.rev)
               Rope.mk (Rope.mk l aa) (Rope.mk ab b)).toList =
            l.toList ++ (Rope.node sr hr' fr er br rl rr).toList := by
        intro a b ha hb hlist
        cases Nat.ble a.ht b.ht
        · cases a with
          | leaf _ =>
            obtain ⟨h1, l1⟩ := Rope.mk_spec hl ha
            obtain ⟨h2, l2⟩ := Rope.mk_spec h1 hb
            exact ⟨h2, by rw [l2, l1, List.append_assoc, hlist]⟩
          | node _ _ _ _ ba all alr =>
            obtain ⟨hall, halr, _, _⟩ := ha
            cases ba with
            | false =>
              obtain ⟨h1, l1⟩ := Rope.mk_spec hl hall
              obtain ⟨h2, l2⟩ := Rope.mk_spec halr hb
              obtain ⟨h3, l3⟩ := Rope.mk_spec h1 h2
              exact ⟨h3, by rw [l3, l1, l2, ← hlist]; simp [Rope.toList, List.append_assoc]⟩
            | true =>
              obtain ⟨h1, l1⟩ := Rope.mk_spec hl (Rope.wf_rev halr)
              obtain ⟨h2, l2⟩ := Rope.mk_spec (Rope.wf_rev hall) hb
              obtain ⟨h3, l3⟩ := Rope.mk_spec h1 h2
              exact ⟨h3, by rw [l3, l1, l2, Rope.toList_rev, Rope.toList_rev, ← hlist]; simp [Rope.toList, List.append_assoc]⟩
        · obtain ⟨h1, l1⟩ := Rope.mk_spec hl ha
          obtain ⟨h2, l2⟩ := Rope.mk_spec h1 hb
          exact ⟨h2, by rw [l2, l1, List.append_assoc, hlist]⟩
      cases br with
      | false => exact hab rl rr hrl hrr rfl
      | true =>
        exact hab rr.rev rl.rev (Rope.wf_rev hrr) (Rope.wf_rev hrl)
          (by simp [Rope.toList_rev, Rope.toList])

private lemma Rope.joinAux_spec :
    ∀ (fuel : ℕ) {l r : Rope}, l.WF → r.WF →
      (Rope.joinAux fuel l r).WF ∧ (Rope.joinAux fuel l r).toList = l.toList ++ r.toList
  | 0, _, _, hl, hr => Rope.mk_spec hl hr
  | fuel + 1, l, r, hl, hr => by
    simp only [Rope.joinAux]
    cases Nat.ble (r.ht + 2) l.ht
    · cases Nat.ble (l.ht + 2) r.ht
      · exact Rope.mk_spec hl hr
      · cases r with
        | leaf _ => exact Rope.mk_spec hl hr
        | node _ _ _ _ br rl rr =>
          obtain ⟨hrl, hrr, _, _⟩ := hr
          cases br with
          | false =>
            obtain ⟨hj, lj⟩ := Rope.joinAux_spec fuel hl hrl
            obtain ⟨hb, lb⟩ := Rope.balL_spec hj hrr
            exact ⟨hb, by rw [lb, lj]; simp [Rope.toList, List.append_assoc]⟩
          | true =>
            obtain ⟨hj, lj⟩ := Rope.joinAux_spec fuel hl (Rope.wf_rev hrr)
            obtain ⟨hb, lb⟩ := Rope.balL_spec hj (Rope.wf_rev hrl)
            exact ⟨hb, by rw [lb, lj, Rope.toList_rev, Rope.toList_rev]; simp [Rope.toList, List.append_assoc]⟩
    · cases l with
      | leaf _ => exact Rope.mk_spec hl hr
      | node _ _ _ _ bl ll lr =>
        obtain ⟨hll, hlr, _, _⟩ := hl
        cases bl with
        | false =>
          obtain ⟨hj, lj⟩ := Rope.joinAux_spec fuel hlr hr
          obtain ⟨hb, lb⟩ := Rope.balR_spec hll hj
          exact ⟨hb, by rw [lb, lj]; simp [Rope.toList, List.append_assoc]⟩
        | true =>
          obtain ⟨hj, lj⟩ := Rope.joinAux_spec fuel (Rope.wf_rev hll) hr
          obtain ⟨hb, lb⟩ := Rope.balR_spec (Rope.wf_rev hlr) hj
          exact ⟨hb, by rw [lb, lj, Rope.toList_rev, Rope.toList_rev]; simp [Rope.toList, List.append_assoc]⟩

private lemma Rope.join_spec {l r : Rope} (hl : l.WF) (hr : r.WF) :
    (l.join r).WF ∧ (l.join r).toList = l.toList ++ r.toList :=
  Rope.joinAux_spec 32 hl hr

private lemma Rope.splitAux_spec :
    ∀ (t : Rope) (flip : Bool) (k : ℕ),
      t.WF → 1 ≤ k → k < t.toList.length →
      let L := if flip then t.toList.reverse else t.toList
      let p := t.splitAux flip k
      p.1.WF ∧ p.2.WF ∧ p.1.toList = L.take k ∧ p.2.toList = L.drop k
  | .leaf _, _, k, _, hk1, hk2 => by simp [Rope.toList] at hk2; omega
  | .node _ _ _ _ b l r, flip, k, hwf, hk1, hk2 => by
    obtain ⟨hl, hr, _, _⟩ := hwf
    have hlsz : l.sz = l.toList.length := Rope.sz_eq hl
    have hrsz : r.sz = r.toList.length := Rope.sz_eq hr
    have hL_same : ∀ (X Y : Rope) (hX : X.WF) (hY : Y.WF) (fX fY : Bool)
        (LX LY : List ℕ)
        (hLX : LX = if fX then X.toList.reverse else X.toList)
        (hLY : LY = if fY then Y.toList.reverse else Y.toList)
        (hXsz : X.sz = LX.length)
        (hklt : k < (LX ++ LY).length),
        (∀ k', 1 ≤ k' → k' < X.toList.length →
          let p := X.splitAux fX k'
          p.1.WF ∧ p.2.WF ∧ p.1.toList = LX.take k' ∧ p.2.toList = LX.drop k') →
        (∀ k', 1 ≤ k' → k' < Y.toList.length →
          let p := Y.splitAux fY k'
          p.1.WF ∧ p.2.WF ∧ p.1.toList = LY.take k' ∧ p.2.toList = LY.drop k') →
        let X' := if fX then X.rev else X
        let Y' := if fY then Y.rev else Y
        let p :=
          match Nat.ble X.sz k with
          | false =>
            let q := X.splitAux fX k
            (q.1, q.2.join Y')
          | true =>
            match Nat.beq k X.sz with
            | true => (X', Y')
            | false =>
              let q := Y.splitAux fY (k - X.sz)
              (X'.join q.1, q.2)
        p.1.WF ∧ p.2.WF ∧ p.1.toList = (LX ++ LY).take k ∧ p.2.toList = (LX ++ LY).drop k := by
      intro X Y hX hY fX fY LX LY hLX hLY hXsz hklt ihX ihY
      have hX'wf : (if fX then X.rev else X).WF := by cases fX <;> [exact hX; exact Rope.wf_rev hX]
      have hY'wf : (if fY then Y.rev else Y).WF := by cases fY <;> [exact hY; exact Rope.wf_rev hY]
      have hX'l : (if fX then X.rev else X).toList = LX := by
        cases fX <;> simp [hLX, Rope.toList_rev]
      have hY'l : (if fY then Y.rev else Y).toList = LY := by
        cases fY <;> simp [hLY, Rope.toList_rev]
      have hXlen : X.toList.length = LX.length := by cases fX <;> simp [hLX]
      have hYlen : Y.toList.length = LY.length := by cases fY <;> simp [hLY]
      cases hle : Nat.ble X.sz k
      · have hlt : k < LX.length := by
          have := lt_of_ble_false hle; omega
        obtain ⟨q1w, q2w, q1l, q2l⟩ := ihX k hk1 (by omega)
        obtain ⟨jw, jl⟩ := Rope.join_spec q2w hY'wf
        refine ⟨q1w, jw, ?_, ?_⟩
        · rw [q1l, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        · rw [jl, q2l, hY'l, List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      · have hge : LX.length ≤ k := by
          have := Nat.le_of_ble_eq_true hle; omega
        cases heq : Nat.beq k X.sz
        · have hne : k ≠ LX.length := by
            intro hc; rw [hc, ← hXsz] at heq; simp at heq
          have hk1' : 1 ≤ k - X.sz := by omega
          have hk2' : k - X.sz < Y.toList.length := by
            simp only [List.length_append] at hklt; omega
          obtain ⟨q1w, q2w, q1l, q2l⟩ := ihY (k - X.sz) hk1' hk2'
          obtain ⟨jw, jl⟩ := Rope.join_spec hX'wf q1w
          refine ⟨jw, q2w, ?_, ?_⟩
          · rw [jl, hX'l, q1l, List.take_append, List.take_of_length_le hge, hXsz]
          · rw [q2l, List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hXsz]
        · have hkeq : k = LX.length := by
            have := Nat.eq_of_beq_eq_true heq; omega
          refine ⟨hX'wf, hY'wf, ?_, ?_⟩
          · rw [hX'l, hkeq, List.take_left]
          · rw [hY'l, hkeq, List.drop_left]
    cases b <;> cases flip
    · simpa [Rope.splitAux, Rope.toList] using
        hL_same l r hl hr false false l.toList r.toList rfl rfl hlsz
          (by simp [Rope.toList] at hk2 ⊢; omega)
          (fun k' h1 h2 => Rope.splitAux_spec l false k' hl h1 h2)
          (fun k' h1 h2 => Rope.splitAux_spec r false k' hr h1 h2)
    · simpa [Rope.splitAux, Rope.toList, List.reverse_append] using
        hL_same r l hr hl true true r.toList.reverse l.toList.reverse rfl rfl
          (by rw [hrsz, List.length_reverse])
          (by simp [Rope.toList] at hk2 ⊢; omega)
          (fun k' h1 h2 => Rope.splitAux_spec r true k' hr h1 h2)
          (fun k' h1 h2 => Rope.splitAux_spec l true k' hl h1 h2)
    · simpa [Rope.splitAux, Rope.toList, List.reverse_append] using
        hL_same r l hr hl true true r.toList.reverse l.toList.reverse rfl rfl
          (by rw [hrsz, List.length_reverse])
          (by simp [Rope.toList] at hk2 ⊢; omega)
          (fun k' h1 h2 => Rope.splitAux_spec r true k' hr h1 h2)
          (fun k' h1 h2 => Rope.splitAux_spec l true k' hl h1 h2)
    · simpa [Rope.splitAux, Rope.toList] using
        hL_same l r hl hr false false l.toList r.toList rfl rfl hlsz
          (by simp [Rope.toList] at hk2 ⊢; omega)
          (fun k' h1 h2 => Rope.splitAux_spec l false k' hl h1 h2)
          (fun k' h1 h2 => Rope.splitAux_spec r false k' hr h1 h2)

/-! ### Balanced Rope Builder from List -/

private def mergePass : List Rope → List Rope
  | a :: b :: rs => Rope.mk a b :: mergePass rs
  | rs => rs

private def mergeLoop : ℕ → List Rope → Option Rope
  | _, [] => none
  | _, [t] => some t
  | 0, _ => none
  | fuel + 1, rs => mergeLoop fuel (mergePass rs)

private def Rope.ofListBalanced (l : List ℕ) : Option Rope :=
  mergeLoop 16 (l.map Rope.leaf)

private lemma mergePass_spec :
    ∀ (rs : List Rope), (∀ t ∈ rs, t.WF) →
      (∀ t ∈ mergePass rs, t.WF) ∧ (mergePass rs).flatMap Rope.toList = rs.flatMap Rope.toList
  | [], _ => ⟨by simp [mergePass], rfl⟩
  | [_], h => ⟨h, rfl⟩
  | a :: b :: rs, h => by
    have ha : a.WF := h a List.mem_cons_self
    have hb : b.WF := h b (List.mem_cons_of_mem a List.mem_cons_self)
    have hrs : ∀ t ∈ rs, t.WF := fun t ht => h t (List.mem_cons_of_mem a (List.mem_cons_of_mem b ht))
    obtain ⟨hmw, hml⟩ := mergePass_spec rs hrs
    obtain ⟨hmkw, hmkl⟩ := Rope.mk_spec ha hb
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hmkw
      · exact hmw t ht'
    · simp only [mergePass, List.flatMap_cons, hmkl, hml, List.append_assoc]

private lemma mergeLoop_spec :
    ∀ (fuel : ℕ) (rs : List Rope) (t : Rope),
      (∀ r ∈ rs, r.WF) → mergeLoop fuel rs = some t →
      t.WF ∧ t.toList = rs.flatMap Rope.toList
  | fuel, [], _, _, h => by cases fuel <;> cases h
  | fuel, [a], t, hwf, h => by
    cases fuel <;> simp only [mergeLoop, Option.some.injEq] at h <;> subst h <;>
      exact ⟨hwf a List.mem_cons_self, by simp⟩
  | 0, _ :: _ :: _, _, _, h => by cases h
  | fuel + 1, a :: b :: rs, t, hwf, h => by
    simp only [mergeLoop] at h
    obtain ⟨hmw, hml⟩ := mergePass_spec (a :: b :: rs) hwf
    obtain ⟨htw, htl⟩ := mergeLoop_spec fuel (mergePass (a :: b :: rs)) t hmw h
    exact ⟨htw, htl.trans hml⟩

private lemma flatMap_leaf_toList : ∀ (l : List ℕ), (l.map Rope.leaf).flatMap Rope.toList = l
  | [] => rfl
  | x :: xs => by simp [Rope.toList, flatMap_leaf_toList xs]

private lemma Rope.ofListBalanced_spec {l : List ℕ} {t : Rope}
    (h : Rope.ofListBalanced l = some t) : t.WF ∧ t.toList = l := by
  obtain ⟨htw, htl⟩ := mergeLoop_spec 16 (l.map Rope.leaf) t (by simp [Rope.WF]) h
  exact ⟨htw, htl.trans (flatMap_leaf_toList l)⟩

/-! ### Checked Rotation, Append, Step, and Chunk Execution -/

private def Rope.rotCheck (parOnly : Bool) (t : Rope) (i : ℕ) : Option Rope :=
  let k := i + 1
  match Nat.ble t.sz k with
  | true => none
  | false =>
    let parOk := match parOnly with
      | false => true
      | true => Nat.beq ((t.sz - k) % 2) 1
    match parOk with
    | false => none
    | true =>
      let p := t.splitAux false k
      match isSq6 (p.1.last + p.2.last) with
      | false => none
      | true => some (p.1.join p.2.rev)

private lemma evenIdx_rot_parity {L R : List ℕ} (hRodd : R.length % 2 = 1) (x : ℕ) :
    EvenIdx (L ++ R) x ↔ EvenIdx (L ++ R.reverse) x := by
  have helper : ∀ (A B : List ℕ), B.length % 2 = 1 → EvenIdx (A ++ B) x → EvenIdx (A ++ B.reverse) x := by
    intro A B hBodd ⟨i, hi, hip⟩
    by_cases hilt : i < A.length
    · refine ⟨i, ?_, hip⟩
      rw [List.getElem?_append_left hilt] at hi ⊢
      exact hi
    · have hge : A.length ≤ i := Nat.le_of_not_lt hilt
      rw [List.getElem?_append_right hge] at hi
      have hltB : i - A.length < B.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
      let j := i - A.length
      let j' := B.length - 1 - j
      have hj'lt : j' < B.reverse.length := by simp [j']; omega
      refine ⟨A.length + j', ?_, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem hj'lt, List.getElem_reverse]
        rw [List.getElem?_eq_getElem hltB] at hi
        have hidx : B.length - 1 - j' = j := by omega
        simpa [hidx, j] using hi
      · omega
  refine ⟨helper L R hRodd, ?_⟩
  intro h
  have := helper L R.reverse (by simpa using hRodd) h
  simpa using this

private lemma rotCheck_sound {parOnly : Bool} {t t' : Rope} {i n u v : ℕ}
    (hwf : t.WF) (hvp : ValidPath n u v t.toList)
    (hrot : t.rotCheck parOnly i = some t') :
    t'.WF ∧ (∃ v', ValidPath n u v' t'.toList) ∧
    (parOnly = true → ∀ x, EvenIdx t.toList x ↔ EvenIdx t'.toList x) := by
  simp only [Rope.rotCheck] at hrot
  have htsz : t.sz = t.toList.length := Rope.sz_eq hwf
  cases hble : Nat.ble t.sz (i + 1)
  · rw [hble] at hrot; dsimp only at hrot
    have hklt : i + 1 < t.toList.length := by
      have := lt_of_ble_false hble; omega
    have hk1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hpar_cond : parOnly = true → (t.toList.length - (i + 1)) % 2 = 1 := by
      intro hp; subst hp
      cases hb : Nat.beq ((t.sz - (i + 1)) % 2) 1
      · rw [hb] at hrot; cases hrot
      · have := Nat.eq_of_beq_eq_true hb; omega
    cases hpar : (match parOnly with | false => true | true => Nat.beq ((t.sz - (i + 1)) % 2) 1)
    · rw [hpar] at hrot; cases hrot
    rw [hpar] at hrot; dsimp only at hrot
    obtain ⟨h1w, h2w, h1l, h2l⟩ := Rope.splitAux_spec t false (i + 1) hwf hk1 hklt
    cases hsq : isSq6 ((t.splitAux false (i + 1)).1.last + (t.splitAux false (i + 1)).2.last)
    · rw [hsq] at hrot; cases hrot
    rw [hsq] at hrot; dsimp only at hrot
    injection hrot with ht'
    subst ht'
    let p := t.splitAux false (i + 1)
    have hp1w : p.1.WF := h1w
    have hp2w : p.2.WF := h2w
    have hp1l : p.1.toList = t.toList.take (i + 1) := by simpa [p] using h1l
    have hp2l : p.2.toList = t.toList.drop (i + 1) := by simpa [p] using h2l
    obtain ⟨hjw, hjl⟩ := Rope.join_spec hp1w (Rope.wf_rev hp2w)
    have htoList : (p.1.join p.2.rev).toList = p.1.toList ++ p.2.toList.reverse := by
      rw [hjl, Rope.toList_rev]
    have hsplit_eq : t.toList = p.1.toList ++ p.2.toList := by
      rw [hp1l, hp2l, List.take_append_drop]
    have hperm : (p.1.toList ++ p.2.toList.reverse).Perm t.toList := by
      rw [hsplit_eq]
      exact List.Perm.append_left p.1.toList (List.reverse_perm p.2.toList)
    refine ⟨hjw, ?_, ?_⟩
    · refine ⟨p.2.first, ?_⟩
      refine {
        nodup := by rw [htoList]; exact hperm.nodup_iff.mpr hvp.nodup
        mem_iff := fun x => by rw [htoList, hperm.mem_iff]; exact hvp.mem_iff x
        head_eq := by
          rw [htoList, head?_append_ne (Rope.toList_ne_nil p.1)]
          have h1 : t.toList.head? = p.1.toList.head? := by
            rw [hsplit_eq, head?_append_ne (Rope.toList_ne_nil p.1)]
          rw [← h1]; exact hvp.head_eq
        last_eq := by
          rw [htoList, getLast?_append_ne (by simp [Rope.toList_ne_nil p.2]),
              List.getLast?_reverse]
          exact (Rope.head?_last?_eq hp2w).1
        chain := by
          rw [htoList]
          apply isSqChain_append
          · rw [hp1l]; exact isSqChain_take hvp.chain (i + 1)
          · apply isSqChain_reverse; rw [hp2l]; exact isSqChain_drop hvp.chain (i + 1)
          · intro a b ha hb
            rw [(Rope.head?_last?_eq hp1w).2] at ha
            rw [List.head?_reverse, (Rope.head?_last?_eq hp2w).2] at hb
            injection ha with ha'; injection hb with hb'; subst ha'; subst hb'
            exact isSq6_sound hsq
      }
    · intro hpt x
      rw [hsplit_eq, htoList]
      have hRlen : p.2.toList.length = t.toList.length - (i + 1) := by
        rw [hp2l, List.length_drop]
      exact evenIdx_rot_parity (by rw [hRlen]; exact hpar_cond hpt) x
  · rw [hble] at hrot; cases hrot

private def Rope.appendCheck (t : Rope) (m : ℕ) : Option Rope :=
  match isSq6 (t.last + m) with
  | false => none
  | true => some (t.join (.leaf m))

private lemma appendCheck_sound {t t' : Rope} {n u v : ℕ}
    (hwf : t.WF) (hvp : ValidPath n u v t.toList)
    (happ : t.appendCheck (n + 1) = some t') :
    t'.WF ∧ ValidPath (n + 1) u (n + 1) t'.toList ∧
    (∀ x, 1 ≤ x → x ≤ n → (EvenIdx t.toList x ↔ EvenIdx t'.toList x)) := by
  simp only [Rope.appendCheck] at happ
  cases hsq : isSq6 (t.last + (n + 1)) <;> rw [hsq] at happ
  · cases happ
  dsimp only at happ
  injection happ with ht'
  subst ht'
  obtain ⟨hjw, hjl⟩ := Rope.join_spec hwf (by trivial : (Rope.leaf (n + 1)).WF)
  have htoList : (t.join (.leaf (n + 1))).toList = t.toList ++ [n + 1] := by
    rw [hjl]; rfl
  refine ⟨hjw, ?_, ?_⟩
  · refine {
      nodup := by
        rw [htoList, List.nodup_append]
        refine ⟨hvp.nodup, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        have := (hvp.mem_iff a).mp ha; omega
      mem_iff := fun x => by
        rw [htoList, List.mem_append, List.mem_singleton, hvp.mem_iff]; omega
      head_eq := by
        rw [htoList, head?_append_ne (Rope.toList_ne_nil t)]
        exact hvp.head_eq
      last_eq := by rw [htoList, List.getLast?_concat]
      chain := by
        rw [htoList]
        apply isSqChain_append hvp.chain (by trivial : IsSqChain [n + 1])
        intro a b ha hb
        rw [(Rope.head?_last?_eq hwf).2] at ha
        simp only [List.head?_cons, Option.some.injEq] at hb
        injection ha with ha'; subst ha'; subst hb
        exact isSq6_sound hsq
    }
  · intro x hx1 hxn
    have hx_ne : x ≠ n + 1 := by omega
    rw [htoList]
    constructor
    · rintro ⟨i, hi, hp⟩
      have hilt : i < t.toList.length := by
        by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
      exact ⟨i, by rw [List.getElem?_append_left hilt]; exact hi, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases hilt : i < t.toList.length
      · rw [List.getElem?_append_left hilt] at hi
        exact ⟨i, hi, hp⟩
      · have hge : t.toList.length ≤ i := Nat.le_of_not_lt hilt
        rw [List.getElem?_append_right hge] at hi
        cases hdiff : i - t.toList.length with
        | zero =>
          rw [hdiff] at hi; simp at hi; exact absurd hi.symm hx_ne
        | succ d =>
          rw [hdiff] at hi; simp at hi

private def runUnres : ℕ → Rope → ℕ → Option (Rope × ℕ)
  | 0, _, _ => none
  | fuel + 1, t, w =>
    let tok := Nat.land w 4095
    let rest := Nat.shiftRight w 12
    match Nat.beq tok 4094 with
    | true => some (t, rest)
    | false =>
      match Nat.beq tok 0 with
      | true => none
      | false =>
        match t.rotCheck false (tok - 1) with
        | none => none
        | some t' => runUnres fuel t' rest

private def runPar : ℕ → Rope → ℕ → Option (Rope × ℕ)
  | 0, _, _ => none
  | fuel + 1, t, w =>
    match Nat.beq w 0 with
    | true => some (t, 0)
    | false =>
      let tok := Nat.land w 4095
      let rest := Nat.shiftRight w 12
      match Nat.beq tok 4095 with
      | true => some (t, rest)
      | false =>
        match Nat.beq tok 0 with
        | true => none
        | false =>
          match t.rotCheck true (tok - 1) with
          | none => none
          | some t' => runPar fuel t' rest

private def runOneStep (t : Rope) (n w : ℕ) : Option Rope :=
  let r0 : Option (Rope × ℕ) :=
    match Nat.beq (Nat.land w 4095) 4094 with
    | true =>
      match runUnres 32 t (Nat.shiftRight w 12) with
      | none => none
      | some (t0, w1) =>
        match Nat.beq t0.last (endVal n) with
        | true => some (t0, w1)
        | false => none
    | false => some (t, w)
  match r0 with
  | none => none
  | some (t0, w1) =>
    match runPar 32 t0 w1 with
    | none => none
    | some (tA, w2) =>
      match tA.appendCheck (n + 1) with
      | none => none
      | some tA' =>
        match runPar 32 tA' w2 with
        | none => none
        | some (t1, _) =>
          match Nat.beq t1.last (endVal (n + 1)) with
          | true => some t1
          | false => none

private def runChunk (t : Rope) (n : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws =>
    match runOneStep t n w with
    | none => false
    | some t1 => runChunk t1 (n + 1) ws

private lemma runUnres_sound :
    ∀ (fuel : ℕ) {t t' : Rope} {w w' n u v : ℕ},
      t.WF → ValidPath n u v t.toList →
      runUnres fuel t w = some (t', w') →
      t'.WF ∧ ∃ v', ValidPath n u v' t'.toList
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, t, t', w, w', n, u, v, hwf, hvp, h => by
    simp only [runUnres] at h
    cases h1 : Nat.beq (Nat.land w 4095) 4094 <;> rw [h1] at h <;> dsimp only at h
    · cases h2 : Nat.beq (Nat.land w 4095) 0 <;> rw [h2] at h <;> dsimp only at h
      · cases hrot : t.rotCheck false (Nat.land w 4095 - 1) <;> rw [hrot] at h <;> dsimp only at h
        · cases h
        · rename_i t1
          obtain ⟨ht1w, ⟨v1, hv1⟩, _⟩ := rotCheck_sound hwf hvp hrot
          exact runUnres_sound fuel ht1w hv1 h
      · cases h
    · injection h with hp; injection hp with ht _; subst ht
      exact ⟨hwf, v, hvp⟩

private lemma runPar_sound :
    ∀ (fuel : ℕ) {t t' : Rope} {w w' n u v : ℕ},
      t.WF → ValidPath n u v t.toList →
      runPar fuel t w = some (t', w') →
      t'.WF ∧ (∃ v', ValidPath n u v' t'.toList) ∧
      (∀ x, EvenIdx t.toList x ↔ EvenIdx t'.toList x)
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, t, t', w, w', n, u, v, hwf, hvp, h => by
    simp only [runPar] at h
    cases hw0 : Nat.beq w 0 <;> rw [hw0] at h <;> dsimp only at h
    · cases h1 : Nat.beq (Nat.land w 4095) 4095 <;> rw [h1] at h <;> dsimp only at h
      · cases h2 : Nat.beq (Nat.land w 4095) 0 <;> rw [h2] at h <;> dsimp only at h
        · cases hrot : t.rotCheck true (Nat.land w 4095 - 1) <;> rw [hrot] at h <;> dsimp only at h
          · cases h
          · rename_i t1
            obtain ⟨ht1w, ⟨v1, hv1⟩, hpar1⟩ := rotCheck_sound hwf hvp hrot
            obtain ⟨ht'w, hv', hpar2⟩ := runPar_sound fuel ht1w hv1 h
            exact ⟨ht'w, hv', fun x => (hpar1 rfl x).trans (hpar2 x)⟩
        · cases h
      · injection h with hp; injection hp with ht _; subst ht
        exact ⟨hwf, ⟨v, hvp⟩, fun _ => Iff.rfl⟩
    · injection h with hp; injection hp with ht _; subst ht
      exact ⟨hwf, ⟨v, hvp⟩, fun _ => Iff.rfl⟩

private lemma validPath_last_eq_of_rope {n u v : ℕ} {t : Rope}
    (hwf : t.WF) (hvp : ValidPath n u v t.toList) : v = t.last := by
  have h1 := hvp.last_eq
  have h2 := (Rope.head?_last?_eq hwf).2
  rw [h2] at h1
  exact (Option.some.inj h1).symm

private lemma runOneStep_sound {t t1 : Rope} {n w : ℕ}
    (hwf : t.WF) (hvp : ValidPath n 1 (endVal n) t.toList)
    (hstep : runOneStep t n w = some t1) :
    MatchedPair n ∧ t1.WF ∧ ValidPath (n + 1) 1 (endVal (n + 1)) t1.toList := by
  simp only [runOneStep] at hstep
  have hr0 : ∃ t0 w1,
      t0.WF ∧ ValidPath n 1 (endVal n) t0.toList ∧
      (match runPar 32 t0 w1 with
       | none => none
       | some (tA, w2) =>
         match tA.appendCheck (n + 1) with
         | none => none
         | some tA' =>
           match runPar 32 tA' w2 with
           | none => none
           | some (t1', _) =>
             match Nat.beq t1'.last (endVal (n + 1)) with
             | true => some t1'
             | false => none) = some t1 := by
    cases hpre : Nat.beq (Nat.land w 4095) 4094 <;> rw [hpre] at hstep <;> dsimp only at hstep
    · exact ⟨t, w, hwf, hvp, hstep⟩
    · cases hu : runUnres 32 t (Nat.shiftRight w 12) <;> rw [hu] at hstep <;> dsimp only at hstep
      · cases hstep
      · rename_i p0
        cases hend : Nat.beq p0.1.last (endVal n) <;> rw [hend] at hstep <;> dsimp only at hstep
        · cases hstep
        · obtain ⟨ht0w, ⟨v0, hv0⟩⟩ := runUnres_sound 32 hwf hvp hu
          have hv0eq : v0 = endVal n :=
            (validPath_last_eq_of_rope ht0w hv0).trans (Nat.eq_of_beq_eq_true hend)
          subst hv0eq
          exact ⟨p0.1, p0.2, ht0w, hv0, hstep⟩
  obtain ⟨t0, w1, ht0w, ht0vp, hrest⟩ := hr0
  cases hA : runPar 32 t0 w1 <;> rw [hA] at hrest <;> dsimp only at hrest
  · cases hrest
  rename_i pA
  obtain ⟨htAw, ⟨vA, htAvp⟩, hparA⟩ := runPar_sound 32 ht0w ht0vp hA
  cases happ : pA.1.appendCheck (n + 1) <;> rw [happ] at hrest <;> dsimp only at hrest
  · cases hrest
  rename_i tA'
  obtain ⟨htA'w, htA'vp, hparApp⟩ := appendCheck_sound htAw htAvp happ
  cases hB : runPar 32 tA' pA.2 <;> rw [hB] at hrest <;> dsimp only at hrest
  · cases hrest
  rename_i pB
  obtain ⟨ht1w, ⟨v1, ht1vp⟩, hparB⟩ := runPar_sound 32 htA'w htA'vp hB
  cases hend1 : Nat.beq pB.1.last (endVal (n + 1)) <;> rw [hend1] at hrest <;> dsimp only at hrest
  · cases hrest
  injection hrest with ht1eq
  subst ht1eq
  have hv1eq : v1 = endVal (n + 1) :=
    (validPath_last_eq_of_rope ht1w ht1vp).trans (Nat.eq_of_beq_eq_true hend1)
  subst hv1eq
  refine ⟨⟨t0.toList, pB.1.toList, ht0vp, ht1vp, ?_⟩, ht1w, ht1vp⟩
  intro x hx1 hxn
  exact (hparA x).trans ((hparApp x hx1 hxn).trans (hparB x))

private lemma runChunk_sound :
    ∀ (ws : List ℕ) (t : Rope) (n : ℕ),
      t.WF → ValidPath n 1 (endVal n) t.toList →
      runChunk t n ws = true →
      ∀ k, n ≤ k → k < n + ws.length → MatchedPair k
  | [], _, _, _, _, _, k, hk1, hk2 => by simp at hk2; omega
  | w :: ws, t, n, hwf, hvp, hchk, k, hk1, hk2 => by
    simp only [runChunk] at hchk
    cases hstep : runOneStep t n w <;> rw [hstep] at hchk <;> dsimp only at hchk
    · cases hchk
    rename_i t1
    obtain ⟨hmp, ht1w, ht1vp⟩ := runOneStep_sound hwf hvp hstep
    by_cases hkn : k = n
    · subst hkn; exact hmp
    · exact runChunk_sound ws t1 (n + 1) ht1w ht1vp hchk k (by omega) (by simp at hk2; omega)

/-! ### Section 4: Gerbicz C = 49 Scaling Engine -/

private def evensOf : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: t => x :: evensOf t

private lemma evensOf_length : ∀ l : List ℕ, (evensOf l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [evensOf]
  | _ :: _ :: t => by simp [evensOf, evensOf_length t]; omega

private lemma mem_evensOf_iff : ∀ (l : List ℕ) (x : ℕ), x ∈ evensOf l ↔ EvenIdx l x
  | [], x => by simp [evensOf, EvenIdx]
  | [a], x => by
    simp only [evensOf, List.mem_singleton, EvenIdx]
    constructor
    · rintro rfl; exact ⟨0, rfl, by simp⟩
    · rintro ⟨i, hi, _⟩
      cases i with
      | zero => simp at hi; exact hi.symm
      | succ _ => simp at hi
  | a :: b :: t, x => by
    simp only [evensOf, List.mem_cons, mem_evensOf_iff t x, EvenIdx]
    constructor
    · rintro (rfl | ⟨i, hi, hp⟩)
      · exact ⟨0, rfl, by simp⟩
      · exact ⟨i + 2, by simpa using hi, by omega⟩
    · rintro ⟨i, hi, hp⟩
      cases i with
      | zero => simp at hi; exact Or.inl hi.symm
      | succ i1 =>
        cases i1 with
        | zero => omega
        | succ i2 => exact Or.inr ⟨i2, by simpa using hi, by omega⟩

private lemma evensOf_nodup : ∀ {l : List ℕ}, l.Nodup → (evensOf l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp [evensOf]
  | a :: b :: t, h => by
    rw [List.nodup_cons, List.nodup_cons] at h
    simp only [evensOf, List.nodup_cons]
    refine ⟨fun ha => ?_, evensOf_nodup h.2.2⟩
    have ⟨i, hi, _⟩ := (mem_evensOf_iff t a).mp ha
    exact h.1 (List.mem_cons_of_mem b (List.mem_of_getElem? hi))

private lemma evenIdx_extra {n : ℕ} {P₀ P₁ : List ℕ}
    (hp0 : ValidPath n 1 (endVal n) P₀)
    (hp1 : ValidPath (n + 1) 1 (endVal (n + 1)) P₁)
    (hpar : ∀ x, 1 ≤ x → x ≤ n → (EvenIdx P₀ x ↔ EvenIdx P₁ x)) :
    EvenIdx P₁ (n + 1) ↔ n % 2 = 0 := by
  have hlen0 : (evensOf P₀).length = (n + 1) / 2 := by
    rw [evensOf_length, validPath_length hp0]
  have hlen1 : (evensOf P₁).length = (n + 2) / 2 := by
    rw [evensOf_length, validPath_length hp1]
  have hnd0 : (evensOf P₀).Nodup := evensOf_nodup hp0.nodup
  have hnd1 : (evensOf P₁).Nodup := evensOf_nodup hp1.nodup
  have hnot0 : n + 1 ∉ evensOf P₀ := by
    intro hm
    have ⟨i, hi, _⟩ := (mem_evensOf_iff P₀ (n + 1)).mp hm
    have := (hp0.mem_iff (n + 1)).mp (List.mem_of_getElem? hi)
    omega
  constructor
  · intro hev
    have hperm : (evensOf P₁).Perm ((n + 1) :: evensOf P₀) := by
      rw [List.perm_ext_iff_of_nodup hnd1 (List.nodup_cons.mpr ⟨hnot0, hnd0⟩)]
      intro x
      rw [List.mem_cons, mem_evensOf_iff, mem_evensOf_iff]
      constructor
      · intro hx1
        have ⟨i, hi, _⟩ := hx1
        have hxr := (hp1.mem_iff x).mp (List.mem_of_getElem? hi)
        by_cases hxn : x = n + 1
        · exact Or.inl hxn
        · exact Or.inr ((hpar x hxr.1 (by omega)).mpr hx1)
      · rintro (rfl | hx0)
        · exact hev
        · have ⟨i, hi, _⟩ := hx0
          have hxr := (hp0.mem_iff x).mp (List.mem_of_getElem? hi)
          exact (hpar x hxr.1 hxr.2).mp hx0
    have hl := hperm.length_eq
    simp only [List.length_cons, hlen0, hlen1] at hl
    omega
  · intro hn0
    by_contra hnev
    have hperm : (evensOf P₁).Perm (evensOf P₀) := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd0]
      intro x
      rw [mem_evensOf_iff, mem_evensOf_iff]
      constructor
      · intro hx1
        have ⟨i, hi, _⟩ := hx1
        have hxr := (hp1.mem_iff x).mp (List.mem_of_getElem? hi)
        have hne : x ≠ n + 1 := fun h => hnev (h ▸ hx1)
        exact (hpar x hxr.1 (by omega)).mpr hx1
      · intro hx0
        have ⟨i, hi, _⟩ := hx0
        have hxr := (hp0.mem_iff x).mp (List.mem_of_getElem? hi)
        exact (hpar x hxr.1 hxr.2).mp hx0
    have hl := hperm.length_eq
    rw [hlen0, hlen1] at hl
    omega

/-! ### Template Items, Block Mapping, and Expansion -/

private inductive TItem where
  | sing (c : ℕ) : TItem
  | blk (c24 : ℕ) (rev : Bool) (ext : Bool) : TItem

private def decodeByte (b : ℕ) : Option TItem :=
  match Nat.ble 1 b && Nat.ble b 24 with
  | true => some (.sing b)
  | false =>
    match Nat.ble 25 b && Nat.ble b 122 with
    | true => some (.blk ((b - 25) / 2) false (Nat.beq ((b - 25) % 2) 1))
    | false =>
      match Nat.ble 125 b && Nat.ble b 222 with
      | true => some (.blk ((b - 125) / 2) true (Nat.beq ((b - 125) % 2) 1))
      | false => none

private def decodeTemplate : ℕ → ℕ → Option (List TItem)
  | 0, w => match Nat.beq w 0 with | true => some [] | false => none
  | fuel + 1, w =>
    match decodeByte (Nat.land w 255) with
    | none => none
    | some it =>
      match decodeTemplate fuel (Nat.shiftRight w 8) with
      | none => none
      | some rest => some (it :: rest)

private def itemValid : TItem → Prop
  | .sing c => 1 ≤ c ∧ c ≤ 24
  | .blk c24 _ _ => c24 ≤ 48

private lemma decodeByte_valid {b : ℕ} {it : TItem} (h : decodeByte b = some it) :
    itemValid it := by
  simp only [decodeByte] at h
  cases h1 : (Nat.ble 1 b && Nat.ble b 24) <;> rw [h1] at h <;> dsimp only at h
  · cases h2 : (Nat.ble 25 b && Nat.ble b 122) <;> rw [h2] at h <;> dsimp only at h
    · cases h3 : (Nat.ble 125 b && Nat.ble b 222) <;> rw [h3] at h <;> dsimp only at h
      · cases h
      · injection h with hit; subst hit
        rw [Bool.and_eq_true] at h3
        have := Nat.le_of_ble_eq_true h3.1; have := Nat.le_of_ble_eq_true h3.2
        simp only [itemValid]; omega
    · injection h with hit; subst hit
      rw [Bool.and_eq_true] at h2
      have := Nat.le_of_ble_eq_true h2.1; have := Nat.le_of_ble_eq_true h2.2
      simp only [itemValid]; omega
  · injection h with hit; subst hit
    rw [Bool.and_eq_true] at h1
    exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.le_of_ble_eq_true h1.2⟩

private lemma decodeTemplate_valid :
    ∀ (fuel w : ℕ) (T : List TItem), decodeTemplate fuel w = some T →
      ∀ it ∈ T, itemValid it
  | 0, w, T, h => by
    simp only [decodeTemplate] at h
    cases hb : Nat.beq w 0 <;> rw [hb] at h <;> dsimp only at h
    · cases h
    · injection h with hT; subst hT; simp
  | fuel + 1, w, T, h => by
    simp only [decodeTemplate] at h
    cases hd : decodeByte (Nat.land w 255) <;> rw [hd] at h <;> dsimp only at h
    · cases h
    rename_i it
    cases hr : decodeTemplate fuel (Nat.shiftRight w 8) <;> rw [hr] at h <;> dsimp only at h
    · cases h
    rename_i rest
    injection h with hT; subst hT
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact decodeByte_valid hd
    · exact decodeTemplate_valid fuel _ rest hr x hxr

private def mapBlock (c24 : ℕ) : List ℕ → Bool → List ℕ
  | [], _ => []
  | x :: xs, true  => (49 * x + c24 - 24) :: mapBlock c24 xs false
  | x :: xs, false => (49 * x + 24 - c24) :: mapBlock c24 xs true

private lemma mapBlock_length (c24 : ℕ) : ∀ (l : List ℕ) (ev : Bool), (mapBlock c24 l ev).length = l.length
  | [], _ => rfl
  | _ :: xs, true => by simp [mapBlock, mapBlock_length c24 xs false]
  | _ :: xs, false => by simp [mapBlock, mapBlock_length c24 xs true]

private lemma mapBlock_getElem? (c24 : ℕ) :
    ∀ (l : List ℕ) (ev : Bool) (j : ℕ),
      (mapBlock c24 l ev)[j]? =
        (l[j]?).map (fun x => if (j % 2 = 0) = (ev = true) then 49 * x + c24 - 24 else 49 * x + 24 - c24)
  | [], _, j => by simp [mapBlock]
  | x :: xs, true, 0 => by simp [mapBlock]
  | x :: xs, false, 0 => by simp [mapBlock]
  | x :: xs, true, j + 1 => by
    simp only [mapBlock, List.getElem?_cons_succ, mapBlock_getElem? c24 xs false j]
    cases xs[j]? with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hj : j % 2 = 0 <;> simp [hj, (by omega : ((j + 1) % 2 = 0) ↔ ¬ (j % 2 = 0))]
  | x :: xs, false, j + 1 => by
    simp only [mapBlock, List.getElem?_cons_succ, mapBlock_getElem? c24 xs true j]
    cases xs[j]? with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hj : j % 2 = 0 <;> simp [hj, (by omega : ((j + 1) % 2 = 0) ↔ ¬ (j % 2 = 0))]

private lemma mapBlock_chain {c24 : ℕ} (hc : c24 ≤ 48) :
    ∀ {l : List ℕ} (ev : Bool),
      IsSqChain l → (∀ x ∈ l, 1 ≤ x) → IsSqChain (mapBlock c24 l ev)
  | [], _, _, _ => trivial
  | [_], true, _, _ => trivial
  | [_], false, _, _ => trivial
  | a :: b :: t, true, hch, hpos => by
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
    obtain ⟨s, hs⟩ := hch.1
    refine ⟨⟨7 * s, ?_⟩, mapBlock_chain hc false hch.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))⟩
    have hsum : (49 * a + c24 - 24) + (49 * b + 24 - c24) = 49 * (a + b) := by omega
    rw [hsum, hs]; ring
  | a :: b :: t, false, hch, hpos => by
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
    obtain ⟨s, hs⟩ := hch.1
    refine ⟨⟨7 * s, ?_⟩, mapBlock_chain hc true hch.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))⟩
    have hsum : (49 * a + 24 - c24) + (49 * b + c24 - 24) = 49 * (a + b) := by omega
    rw [hsum, hs]; ring

private lemma mapBlock_nodup {c24 : ℕ} (hc : c24 ≤ 48) {l : List ℕ}
    (hnd : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x) : (mapBlock c24 l true).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.val < l.length := by rw [← mapBlock_length c24 l true]; exact i.isLt
  have hj : j.val < l.length := by rw [← mapBlock_length c24 l true]; exact j.isLt
  have h1 := mapBlock_getElem? c24 l true i.val
  have h2 := mapBlock_getElem? c24 l true j.val
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi] at h1
  rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hj] at h2
  simp only [Option.map_some, Option.some.injEq, eq_iff_iff, iff_true] at h1 h2
  have hval : (if i.val % 2 = 0 then 49 * l[i.val] + c24 - 24 else 49 * l[i.val] + 24 - c24) =
      (if j.val % 2 = 0 then 49 * l[j.val] + c24 - 24 else 49 * l[j.val] + 24 - c24) := by
    have hij' : (mapBlock c24 l true)[i.val] = (mapBlock c24 l true)[j.val] := hij
    rw [← h1, ← h2, hij']
  have hxi : 1 ≤ l[i.val] := hpos _ (List.getElem_mem hi)
  have hxj : 1 ≤ l[j.val] := hpos _ (List.getElem_mem hj)
  have hxeq : l[i.val] = l[j.val] := by
    split_ifs at hval <;> omega
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hxeq)

private def expandItem (P₀ P₁ : List ℕ) : TItem → List ℕ
  | .sing c => [c]
  | .blk c24 rev ext =>
    let base := mapBlock c24 (if ext then P₁ else P₀) true
    if rev then base.reverse else base

private def expandTemplate (P₀ P₁ : List ℕ) (T : List TItem) : List ℕ :=
  T.flatMap (expandItem P₀ P₁)

private def itemEnter (n0p : ℕ) : TItem → ℕ
  | .sing c => c
  | .blk c24 false _ => 25 + c24
  | .blk c24 true ext =>
    match Nat.beq ((n0p + (match ext with | true => 1 | false => 0)) % 2) 1 with
    | true => 123 + c24
    | false => 416 - c24

private def itemExit (n0p : ℕ) : TItem → ℕ
  | .sing c => c
  | .blk c24 false ext =>
    match Nat.beq ((n0p + (match ext with | true => 1 | false => 0)) % 2) 1 with
    | true => 123 + c24
    | false => 416 - c24
  | .blk c24 true _ => 25 + c24

private def itemLenPar (n0p : ℕ) : TItem → ℕ
  | .sing _ => 1
  | .blk _ _ ext => (n0p + (match ext with | true => 1 | false => 0)) % 2

private lemma expandItem_length {n0 : ℕ} {P₀ P₁ : List ℕ}
    (hp0 : ValidPath n0 1 (endVal n0) P₀)
    (hp1 : ValidPath (n0 + 1) 1 (endVal (n0 + 1)) P₁) (it : TItem) :
    (expandItem P₀ P₁ it).length % 2 = itemLenPar (n0 % 2) it ∧
    1 ≤ (expandItem P₀ P₁ it).length := by
  cases it with
  | sing c => simp [expandItem, itemLenPar]
  | blk c24 rev ext =>
    have hl0 : P₀.length = n0 := validPath_length hp0
    have hl1 : P₁.length = n0 + 1 := validPath_length hp1
    have hpos0 : 1 ≤ n0 := ((hp0.mem_iff 1).mp (List.mem_of_head? hp0.head_eq)).2
    cases rev <;> cases ext <;> simp [expandItem, itemLenPar, mapBlock_length, hl0, hl1] <;> omega

private lemma expandItem_head_last {n0 : ℕ} {P₀ P₁ : List ℕ}
    (hp0 : ValidPath n0 1 (endVal n0) P₀)
    (hp1 : ValidPath (n0 + 1) 1 (endVal (n0 + 1)) P₁)
    {it : TItem} (hval : itemValid it) :
    (expandItem P₀ P₁ it).head? = some (itemEnter (n0 % 2) it) ∧
    (expandItem P₀ P₁ it).getLast? = some (itemExit (n0 % 2) it) := by
  cases it with
  | sing c => exact ⟨rfl, rfl⟩
  | blk c24 rev ext =>
    have hc : c24 ≤ 48 := hval
    have hbase : ∀ (m : ℕ) (P : List ℕ), ValidPath m 1 (endVal m) P →
        (mapBlock c24 P true).head? = some (25 + c24) ∧
        (mapBlock c24 P true).getLast? =
          some (match Nat.beq (m % 2) 1 with | true => 123 + c24 | false => 416 - c24) := by
      intro m P hP
      have hlen : P.length = m := validPath_length hP
      have hm1 : 1 ≤ m := ((hP.mem_iff 1).mp (List.mem_of_head? hP.head_eq)).2
      constructor
      · cases P with
        | nil => simp at hlen; omega
        | cons a t =>
          have ha : a = 1 := Option.some.inj (by simpa using hP.head_eq)
          subst ha; simp [mapBlock]; omega
      · rw [List.getLast?_eq_getElem?, mapBlock_length, mapBlock_getElem?, hlen]
        have hlast : P[m - 1]? = some (endVal m) := by
          have h1 : P.getLast? = P[P.length - 1]? := List.getLast?_eq_getElem?
          rw [hlen] at h1
          exact h1.symm.trans hP.last_eq
        rw [hlast]
        simp only [Option.map_some, Option.some.injEq]
        cases hm2 : Nat.beq (m % 2) 1
        · have hme : m % 2 = 0 := by
            have : m % 2 ≠ 1 := fun h => by rw [h] at hm2; cases hm2
            omega
          have hodd : ¬ ((m - 1) % 2 = 0) := by omega
          simp only [endVal, hm2, hodd, eq_iff_iff, iff_true, ↓reduceIte]
        · have hmo : m % 2 = 1 := Nat.eq_of_beq_eq_true hm2
          have hev : (m - 1) % 2 = 0 := by omega
          simp only [endVal, hm2, hev, ↓reduceIte]
          omega
    cases ext with
    | false =>
      obtain ⟨hh, hl⟩ := hbase n0 P₀ hp0
      have hmod : (n0 % 2 + 0) % 2 = n0 % 2 := by omega
      cases rev with
      | false =>
        simp only [expandItem, itemEnter, itemExit, Bool.false_eq_true, ↓reduceIte, hmod]
        exact ⟨hh, hl⟩
      | true =>
        simp only [expandItem, itemEnter, itemExit, Bool.false_eq_true, ↓reduceIte, hmod,
            List.head?_reverse, List.getLast?_reverse]
        exact ⟨hl, hh⟩
    | true =>
      obtain ⟨hh, hl⟩ := hbase (n0 + 1) P₁ hp1
      have hmod : (n0 % 2 + 1) % 2 = (n0 + 1) % 2 := by omega
      cases rev with
      | false =>
        simp only [expandItem, itemEnter, itemExit, ↓reduceIte, hmod]
        exact ⟨hh, hl⟩
      | true =>
        simp only [expandItem, itemEnter, itemExit, ↓reduceIte, hmod,
            List.head?_reverse, List.getLast?_reverse]
        exact ⟨hl, hh⟩

/-! ### Boolean Template Checker and Complete Soundness -/

private structure TScan where
  sMask : ℕ
  bMask : ℕ
  eMask : ℕ
  sEven : ℕ
  bShift : ℕ
  posPar : ℕ
  prevExit : ℕ

private def edgeCheck (n0p prevExit : ℕ) (it : TItem) : Bool :=
  match Nat.beq prevExit 0 with
  | true => match it with | .sing 1 => true | _ => false
  | false => isSq6 (prevExit + itemEnter n0p it)

private lemma edgeCheck_sound {n0p prevExit : ℕ} {it : TItem}
    (h : edgeCheck n0p prevExit it = true) :
    (prevExit = 0 → it = .sing 1) ∧
    (prevExit ≠ 0 → IsSquare (prevExit + itemEnter n0p it)) := by
  simp only [edgeCheck] at h
  cases hpe : Nat.beq prevExit 0 <;> rw [hpe] at h <;> dsimp only at h
  · have hne0 : prevExit ≠ 0 := fun h0 => by rw [h0] at hpe; cases hpe
    exact ⟨fun h0 => absurd h0 hne0, fun _ => isSq6_sound h⟩
  · have heq0 : prevExit = 0 := Nat.eq_of_beq_eq_true hpe
    cases it with
    | sing c =>
      cases c with
      | zero => cases h
      | succ c' =>
        cases c' with
        | zero => exact ⟨fun _ => rfl, fun hne => absurd heq0 hne⟩
        | succ _ => cases h
    | blk _ _ _ => cases h

private def nextBShift (posPar lpar bShift c24 : ℕ) (rev : Bool) : ℕ :=
  let sh := match rev with
    | false => Nat.beq posPar 1
    | true => Nat.beq ((posPar + lpar + 1) % 2) 1
  match sh with
  | true => Nat.lor bShift (Nat.shiftLeft 1 c24)
  | false => bShift

private def nextEMask (eMask c24 : ℕ) (ext : Bool) : ℕ :=
  match ext with
  | true => Nat.lor eMask (Nat.shiftLeft 1 c24)
  | false => eMask

private def scanItems (n0p : ℕ) : List TItem → TScan → Option TScan
  | [], st => some st
  | it :: rest, st =>
    let ex := itemExit n0p it
    let lpar := itemLenPar n0p it
    match edgeCheck n0p st.prevExit it with
    | false => none
    | true =>
      match it with
      | .sing c =>
        let bit := Nat.shiftLeft 1 c
        match Nat.beq (Nat.land st.sMask bit) 0 with
        | false => none
        | true =>
          let sEv' := match Nat.beq st.posPar 0 with
            | true => Nat.lor st.sEven bit
            | false => st.sEven
          scanItems n0p rest {
            sMask := Nat.lor st.sMask bit
            bMask := st.bMask
            eMask := st.eMask
            sEven := sEv'
            bShift := st.bShift
            posPar := (st.posPar + 1) % 2
            prevExit := ex
          }
      | .blk c24 rev ext =>
        let bit := Nat.shiftLeft 1 c24
        match Nat.beq (Nat.land st.bMask bit) 0 with
        | false => none
        | true =>
          scanItems n0p rest {
            sMask := st.sMask
            bMask := Nat.lor st.bMask bit
            eMask := nextEMask st.eMask c24 ext
            sEven := st.sEven
            bShift := nextBShift st.posPar lpar st.bShift c24 rev
            posPar := (st.posPar + lpar) % 2
            prevExit := ex
          }

private def wantEMask (r n0p ext : ℕ) : ℕ :=
  match Nat.beq n0p 0 with
  | true => Nat.shiftLeft 1 (r + ext - 24) - 1
  | false => Nat.shiftLeft 1 49 - Nat.shiftLeft 1 (73 - (r + ext))

private def checkOneTemplate (r n0p ext w : ℕ) : Option (List TItem × ℕ × ℕ) :=
  match decodeTemplate 73 w with
  | none => none
  | some T =>
    let init : TScan := ⟨0, 0, 0, 0, 0, 0, 0⟩
    match scanItems n0p T init with
    | none => none
    | some st =>
      let wantEnd := endVal (49 * n0p + r + ext)
      let ok :=
        Nat.beq st.sMask (Nat.shiftLeft 1 25 - 2) &&
        Nat.beq st.bMask (Nat.shiftLeft 1 49 - 1) &&
        Nat.beq st.eMask (wantEMask r n0p ext) &&
        match T.getLast? with
        | some (.sing c) => Nat.beq c wantEnd
        | _ => false
      match ok with
      | true => some (T, st.sEven, st.bShift)
      | false => none

private def checkTemplatePair (r n0p w0 w1 : ℕ) : Bool :=
  match checkOneTemplate r n0p 0 w0, checkOneTemplate r n0p 1 w1 with
  | some (_, s0, b0), some (_, s1, b1) =>
    Nat.beq s0 s1 && Nat.beq b0 b1
  | _, _ => false

private lemma scanItems_sEven_unchanged (n0p c : ℕ) :
    ∀ (T : List TItem) (a b : TScan),
      scanItems n0p T a = some b → .sing c ∉ T → b.sEven.testBit c = a.sEven.testBit c
  | [], a, b, h, _ => by simp only [scanItems, Option.some.injEq] at h; subst h; rfl
  | it :: rest, a, b, h, hnot => by
    have hne : it ≠ .sing c := fun hc => hnot (hc ▸ List.mem_cons_self)
    have hnr : .sing c ∉ rest := fun hm => hnot (List.mem_cons_of_mem it hm)
    simp only [scanItems] at h
    cases he : edgeCheck n0p a.prevExit it <;> rw [he] at h <;> dsimp only at h
    · cases h
    cases it with
    | sing c' =>
      dsimp only at h
      cases hb : Nat.beq (Nat.land a.sMask (Nat.shiftLeft 1 c')) 0 <;> rw [hb] at h <;> dsimp only at h
      · cases h
      have hcc' : c ≠ c' := fun heq => hne (by rw [heq])
      have ih := scanItems_sEven_unchanged n0p c rest _ b h hnr
      rw [ih]
      cases Nat.beq a.posPar 0
      · rfl
      · simp only [testBit_natLor, testBit_one_shiftLeft, hcc', decide_false, Bool.or_false]
    | blk c24' r' e' =>
      dsimp only at h
      cases hb : Nat.beq (Nat.land a.bMask (Nat.shiftLeft 1 c24')) 0 <;> rw [hb] at h <;> dsimp only at h
      · cases h
      have ih := scanItems_sEven_unchanged n0p c rest _ b h hnr
      exact ih

private lemma scanItems_bShift_unchanged (n0p c24 : ℕ) :
    ∀ (T : List TItem) (a b : TScan),
      scanItems n0p T a = some b → (∀ r e, .blk c24 r e ∉ T) → b.bShift.testBit c24 = a.bShift.testBit c24
  | [], a, b, h, _ => by simp only [scanItems, Option.some.injEq] at h; subst h; rfl
  | it :: rest, a, b, h, hnot => by
    have hnr : ∀ r e, .blk c24 r e ∉ rest := fun r e hm => hnot r e (List.mem_cons_of_mem it hm)
    simp only [scanItems] at h
    cases he : edgeCheck n0p a.prevExit it <;> rw [he] at h <;> dsimp only at h
    · cases h
    cases it with
    | sing c' =>
      dsimp only at h
      cases hb : Nat.beq (Nat.land a.sMask (Nat.shiftLeft 1 c')) 0 <;> rw [hb] at h <;> dsimp only at h
      · cases h
      have ih := scanItems_bShift_unchanged n0p c24 rest _ b h hnr
      exact ih
    | blk c24' r' e' =>
      dsimp only at h
      cases hb : Nat.beq (Nat.land a.bMask (Nat.shiftLeft 1 c24')) 0 <;> rw [hb] at h <;> dsimp only at h
      · cases h
      have hne : c24 ≠ c24' := fun heq => hnot r' e' (heq ▸ List.mem_cons_self)
      have ih := scanItems_bShift_unchanged n0p c24 rest _ b h hnr
      rw [ih]
      simp only [nextBShift]
      cases (match r' with
        | false => Nat.beq a.posPar 1
        | true => Nat.beq ((a.posPar + itemLenPar n0p (.blk c24' r' e') + 1) % 2) 1)
      · rfl
      · simp only [testBit_natLor, testBit_one_shiftLeft, hne, decide_false, Bool.or_false]

private lemma scanItems_spec {n0 : ℕ} {P₀ P₁ : List ℕ}
    (hp0 : ValidPath n0 1 (endVal n0) P₀)
    (hp1 : ValidPath (n0 + 1) 1 (endVal (n0 + 1)) P₁) :
    ∀ (T : List TItem) (st st' : TScan),
      (∀ it ∈ T, itemValid it) →
      (st.posPar < 2) →
      (∀ c, st.sMask.testBit c = false → st.sEven.testBit c = false) →
      (∀ c24, st.bMask.testBit c24 = false → st.bShift.testBit c24 = false) →
      scanItems (n0 % 2) T st = some st' →
      (IsSqChain (expandTemplate P₀ P₁ T)) ∧
      (st.prevExit = 0 → ∀ it, T.head? = some it → it = .sing 1) ∧
      (st.prevExit ≠ 0 → ∀ a, (expandTemplate P₀ P₁ T).head? = some a → IsSquare (st.prevExit + a)) ∧
      (∀ c, .sing c ∈ T → st.sMask.testBit c = false) ∧
      (∀ c24 rev ext, .blk c24 rev ext ∈ T → st.bMask.testBit c24 = false) ∧
      (∀ (k₁ k₂ c : ℕ), T[k₁]? = some (.sing c) → T[k₂]? = some (.sing c) → k₁ = k₂) ∧
      (∀ (k₁ k₂ c24 : ℕ) (r₁ r₂ e₁ e₂ : Bool), T[k₁]? = some (.blk c24 r₁ e₁) → T[k₂]? = some (.blk c24 r₂ e₂) → k₁ = k₂) ∧
      (∀ c, st'.sMask.testBit c = true ↔ st.sMask.testBit c = true ∨ .sing c ∈ T) ∧
      (∀ c24, st'.bMask.testBit c24 = true ↔ st.bMask.testBit c24 = true ∨ ∃ r e, .blk c24 r e ∈ T) ∧
      (∀ c24, st'.eMask.testBit c24 = true ↔ st.eMask.testBit c24 = true ∨ ∃ r, .blk c24 r true ∈ T) ∧
      (∀ (k c : ℕ), T[k]? = some (.sing c) →
        (st'.sEven.testBit c = true ↔ (st.posPar + (expandTemplate P₀ P₁ (T.take k)).length) % 2 = 0)) ∧
      (∀ (k c24 : ℕ) (rev ext : Bool), T[k]? = some (.blk c24 rev ext) →
        (st'.bShift.testBit c24 = true ↔
          let off := st.posPar + (expandTemplate P₀ P₁ (T.take k)).length
          let L := (expandItem P₀ P₁ (.blk c24 rev ext)).length
          if !rev then off % 2 = 1 else (off + L + 1) % 2 = 1)) := by
  intro T
  induction T with
  | nil =>
    intro st st' _ _ _ _ h
    simp only [scanItems, Option.some.injEq] at h; subst h
    refine ⟨trivial, by simp, by simp [expandTemplate], by simp, by simp,
      by intro _ _ _ h1; simp at h1, by intro _ _ _ _ _ _ _ h1; simp at h1,
      by simp, by simp, by simp, by intro _ _ h1; simp at h1, by intro _ _ _ _ h1; simp at h1⟩
  | cons it rest ih =>
    intro st st' hval hpp2 hs_sub hb_sub h
    have hitv : itemValid it := hval it List.mem_cons_self
    have hrestv : ∀ x ∈ rest, itemValid x := fun x hx => hval x (List.mem_cons_of_mem it hx)
    have ⟨hlpar, hlen1⟩ := expandItem_length hp0 hp1 it
    have ⟨hhead, hlast⟩ := expandItem_head_last hp0 hp1 hitv
    have hit_ne : expandItem P₀ P₁ it ≠ [] := fun hc => by rw [hc] at hlen1; simp at hlen1
    have hit_chain : IsSqChain (expandItem P₀ P₁ it) := by
      cases it with
      | sing c => trivial
      | blk c24 rev ext =>
        have hch_base : IsSqChain (mapBlock c24 (if ext then P₁ else P₀) true) := by
          cases ext
          · exact mapBlock_chain hitv true hp0.chain (fun x hx => ((hp0.mem_iff x).mp hx).1)
          · exact mapBlock_chain hitv true hp1.chain (fun x hx => ((hp1.mem_iff x).mp hx).1)
        cases rev
        · simpa [expandItem] using hch_base
        · simpa [expandItem] using isSqChain_reverse hch_base
    simp only [scanItems] at h
    cases hec : edgeCheck (n0 % 2) st.prevExit it <;> rw [hec] at h <;> dsimp only at h
    · cases h
    have hedge := edgeCheck_sound hec
    have hex_ne0 : itemExit (n0 % 2) it ≠ 0 := by
      cases it with
      | sing c => simp only [itemExit]; exact hitv.1 |> fun h1 => by omega
      | blk c24 rev ext =>
        have : c24 ≤ 48 := hitv
        cases rev with
        | false => simp only [itemExit]; split <;> omega
        | true => simp only [itemExit]; omega
    have hhead_full : (expandTemplate P₀ P₁ (it :: rest)).head? = some (itemEnter (n0 % 2) it) := by
      simp only [expandTemplate, List.flatMap_cons]
      rw [head?_append_ne hit_ne]; exact hhead
    cases it with
    | sing c =>
      dsimp only at h
      cases hbit : Nat.beq (Nat.land st.sMask (Nat.shiftLeft 1 c)) 0 <;> rw [hbit] at h <;> dsimp only at h
      · cases h
      have hsc_false : st.sMask.testBit c = false :=
        (land_one_shiftLeft_eq_zero_iff st.sMask c).mp (Nat.eq_of_beq_eq_true hbit)
      let st1 : TScan := {
        sMask := Nat.lor st.sMask (Nat.shiftLeft 1 c)
        bMask := st.bMask
        eMask := st.eMask
        sEven := match Nat.beq st.posPar 0 with
          | true => Nat.lor st.sEven (Nat.shiftLeft 1 c)
          | false => st.sEven
        bShift := st.bShift
        posPar := (st.posPar + 1) % 2
        prevExit := itemExit (n0 % 2) (.sing c)
      }
      have hs1_sub : ∀ c', st1.sMask.testBit c' = false → st1.sEven.testBit c' = false := by
        intro c' h'
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
        have hprev := hs_sub c' h'.1
        dsimp only [st1]
        cases Nat.beq st.posPar 0
        · exact hprev
        · simp only [testBit_natLor, testBit_one_shiftLeft, hprev, h'.2, decide_false, Bool.or_false]
      obtain ⟨hch_r, _, hlink_r, hs_r, hb_r, hs_u, hb_u, hsm_r, hbm_r, hem_r, hsev_r, hbsh_r⟩ :=
        ih st1 st' hrestv (by simp [st1]; omega) hs1_sub hb_sub h
      have hc_not_rest : .sing c ∉ rest := by
        intro hm
        have := hs_r c hm
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, decide_true, Bool.or_true] at this
        cases this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [expandTemplate, List.flatMap_cons]
        apply isSqChain_append hit_chain hch_r
        intro a b ha hb
        rw [hlast] at ha; injection ha with ha'; subst ha'
        exact hlink_r hex_ne0 b hb
      · intro h0 it' hit'; simp only [List.head?_cons, Option.some.injEq] at hit'; subst hit'
        exact hedge.1 h0
      · intro hne a ha
        rw [hhead_full] at ha; injection ha with ha'; subst ha'
        exact hedge.2 hne
      · intro c' hc'
        rcases List.mem_cons.mp hc' with heq | hr'
        · injection heq with hce; subst hce; exact hsc_false
        · have := hs_r c' hr'
          simp only [st1, testBit_natLor, Bool.or_eq_false_iff] at this
          exact this.1
      · intro c24 rev ext hm
        rcases List.mem_cons.mp hm with heq | hr'
        · cases heq
        · exact hb_r c24 rev ext hr'
      · intro k₁ k₂ c' hk₁ hk₂
        cases k₁ <;> cases k₂
        · rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk₁
          injection hk₁ with hce; subst hce
          simp only [List.getElem?_cons_succ] at hk₂
          exact absurd (List.mem_of_getElem? hk₂) hc_not_rest
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk₂
          injection hk₂ with hce; subst hce
          simp only [List.getElem?_cons_succ] at hk₁
          exact absurd (List.mem_of_getElem? hk₁) hc_not_rest
        · simp only [List.getElem?_cons_succ] at hk₁ hk₂
          exact congrArg Nat.succ (hs_u _ _ c' hk₁ hk₂)
      · intro k₁ k₂ c24 r₁ r₂ e₁ e₂ hk₁ hk₂
        cases k₁ <;> cases k₂ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hk₁ hk₂
        · cases hk₁
        · cases hk₁
        · cases hk₂
        · exact congrArg Nat.succ (hb_u _ _ c24 r₁ r₂ e₁ e₂ hk₁ hk₂)
      · intro c'
        rw [hsm_r c', List.mem_cons]
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h1 | rfl) | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | (heq | h2))
          · exact Or.inl (Or.inl h1)
          · injection heq with hce; exact Or.inl (Or.inr hce)
          · exact Or.inr h2
      · intro c24
        rw [hbm_r c24]
        simp only [st1, List.mem_cons, reduceCtorEq, false_or]
      · intro c24
        rw [hem_r c24]
        simp only [st1, List.mem_cons, reduceCtorEq, false_or]
      · intro k c' hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          injection hk with hce; subst hce
          have hunch := scanItems_sEven_unchanged (n0 % 2) c rest st1 st' h hc_not_rest
          rw [hunch]
          simp only [List.take_zero, expandTemplate, List.flatMap_nil, List.length_nil, Nat.add_zero]
          have hse0 : st.sEven.testBit c = false := hs_sub c hsc_false
          cases hpp : Nat.beq st.posPar 0
          · have hne0 : st.posPar ≠ 0 := fun h0 => by rw [h0] at hpp; cases hpp
            simp [st1, hpp, hse0]; omega
          · have heq0 : st.posPar = 0 := Nat.eq_of_beq_eq_true hpp
            simp [st1, heq0]
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          rw [hsev_r k' c' hk]
          simp only [st1, List.take_succ_cons, expandTemplate, List.flatMap_cons, List.length_append,
              expandItem, List.length_singleton]
          omega
      · intro k c24 rev ext hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          rw [hbsh_r k' c24 rev ext hk]
          simp only [st1, List.take_succ_cons, expandTemplate, List.flatMap_cons, List.length_append,
              expandItem, List.length_singleton]
          cases rev <;> simp <;> omega
    | blk c24 rev ext =>
      dsimp only at h
      cases hbit : Nat.beq (Nat.land st.bMask (Nat.shiftLeft 1 c24)) 0 <;> rw [hbit] at h <;> dsimp only at h
      · cases h
      have hbc_false : st.bMask.testBit c24 = false :=
        (land_one_shiftLeft_eq_zero_iff st.bMask c24).mp (Nat.eq_of_beq_eq_true hbit)
      let lpar := itemLenPar (n0 % 2) (.blk c24 rev ext)
      let st1 : TScan := {
        sMask := st.sMask
        bMask := Nat.lor st.bMask (Nat.shiftLeft 1 c24)
        eMask := nextEMask st.eMask c24 ext
        sEven := st.sEven
        bShift := nextBShift st.posPar lpar st.bShift c24 rev
        posPar := (st.posPar + lpar) % 2
        prevExit := itemExit (n0 % 2) (.blk c24 rev ext)
      }
      have hb1_sub : ∀ c', st1.bMask.testBit c' = false → st1.bShift.testBit c' = false := by
        intro c' h'
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
        have hprev := hb_sub c' h'.1
        dsimp only [st1, nextBShift]
        cases (match rev with | false => Nat.beq st.posPar 1 | true => Nat.beq ((st.posPar + lpar + 1) % 2) 1)
        · exact hprev
        · simp only [testBit_natLor, testBit_one_shiftLeft, hprev, h'.2, decide_false, Bool.or_false]
      have hst1 : scanItems (n0 % 2) rest st1 = some st' := h
      obtain ⟨hch_r, _, hlink_r, hs_r, hb_r, hs_u, hb_u, hsm_r, hbm_r, hem_r, hsev_r, hbsh_r⟩ :=
        ih st1 st' hrestv (by simp [st1]; omega) hs_sub hb1_sub hst1
      have hc24_not_rest : ∀ r' e', .blk c24 r' e' ∉ rest := by
        intro r' e' hm
        have := hb_r c24 r' e' hm
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, decide_true, Bool.or_true] at this
        cases this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [expandTemplate, List.flatMap_cons]
        apply isSqChain_append hit_chain hch_r
        intro a b ha hb
        rw [hlast] at ha; injection ha with ha'; subst ha'
        exact hlink_r hex_ne0 b hb
      · intro h0 it' hit'; simp only [List.head?_cons, Option.some.injEq] at hit'; subst hit'
        exact hedge.1 h0
      · intro hne a ha
        rw [hhead_full] at ha; injection ha with ha'; subst ha'
        exact hedge.2 hne
      · intro c' hm
        rcases List.mem_cons.mp hm with heq | hr'
        · cases heq
        · exact hs_r c' hr'
      · intro c24' r' e' hm
        rcases List.mem_cons.mp hm with heq | hr'
        · injection heq with hc' _ _; subst hc'; exact hbc_false
        · have := hb_r c24' r' e' hr'
          simp only [st1, testBit_natLor, Bool.or_eq_false_iff] at this
          exact this.1
      · intro k₁ k₂ c' hk₁ hk₂
        cases k₁ <;> cases k₂ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hk₁ hk₂
        · cases hk₁
        · cases hk₁
        · cases hk₂
        · exact congrArg Nat.succ (hs_u _ _ c' hk₁ hk₂)
      · intro k₁ k₂ c24' r₁ r₂ e₁ e₂ hk₁ hk₂
        cases k₁ <;> cases k₂
        · rfl
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk₁
          injection hk₁ with hc' _ _; subst hc'
          simp only [List.getElem?_cons_succ] at hk₂
          exact absurd (List.mem_of_getElem? hk₂) (hc24_not_rest r₂ e₂)
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk₂
          injection hk₂ with hc' _ _; subst hc'
          simp only [List.getElem?_cons_succ] at hk₁
          exact absurd (List.mem_of_getElem? hk₁) (hc24_not_rest r₁ e₁)
        · simp only [List.getElem?_cons_succ] at hk₁ hk₂
          exact congrArg Nat.succ (hb_u _ _ c24' r₁ r₂ e₁ e₂ hk₁ hk₂)
      · intro c'
        rw [hsm_r c']
        simp only [st1, List.mem_cons, reduceCtorEq, false_or]
      · intro c24'
        rw [hbm_r c24']
        simp only [st1, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((h1 | rfl) | ⟨r', e', h2⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨rev, ext, Or.inl rfl⟩
          · exact Or.inr ⟨r', e', Or.inr h2⟩
        · rintro (h1 | ⟨r', e', heq | h2⟩)
          · exact Or.inl (Or.inl h1)
          · injection heq with hc' _ _; exact Or.inl (Or.inr hc')
          · exact Or.inr ⟨r', e', h2⟩
      · intro c24'
        rw [hem_r c24']
        cases ext with
        | false =>
          simp only [st1, nextEMask, List.mem_cons]
          constructor
          · rintro (h1 | ⟨r', h2⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨r', Or.inr h2⟩
          · rintro (h1 | ⟨r', heq | h2⟩)
            · exact Or.inl h1
            · cases heq
            · exact Or.inr ⟨r', h2⟩
        | true =>
          simp only [st1, nextEMask, testBit_natLor, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
          constructor
          · rintro ((h1 | rfl) | ⟨r', h2⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨rev, Or.inl rfl⟩
            · exact Or.inr ⟨r', Or.inr h2⟩
          · rintro (h1 | ⟨r', heq | h2⟩)
            · exact Or.inl (Or.inl h1)
            · injection heq with hc' _ _; exact Or.inl (Or.inr hc')
            · exact Or.inr ⟨r', h2⟩
      · intro k c' hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          rw [hsev_r k' c' hk]
          simp only [st1, List.take_succ_cons, expandTemplate, List.flatMap_cons, List.length_append]
          omega
      · intro k c24' r' e' hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          injection hk with hc' hr' he'; subst hc'; subst hr'; subst he'
          have hunch := scanItems_bShift_unchanged (n0 % 2) c24 rest st1 st' hst1 hc24_not_rest
          rw [hunch]
          simp only [List.take_zero, expandTemplate, List.flatMap_nil, List.length_nil, Nat.add_zero]
          have hbs0 : st.bShift.testBit c24 = false := hb_sub c24 hbc_false
          cases rev with
          | false =>
            cases hsp : Nat.beq st.posPar 1
            · have hne1 : st.posPar ≠ 1 := fun h1 => by rw [h1] at hsp; cases hsp
              simp [st1, nextBShift, hsp, hbs0]; omega
            · have heq1 : st.posPar = 1 := Nat.eq_of_beq_eq_true hsp
              simp [st1, nextBShift, heq1]
          | true =>
            cases hsp : Nat.beq ((st.posPar + lpar + 1) % 2) 1
            · have hne1 : (st.posPar + lpar + 1) % 2 ≠ 1 := fun h1 => by rw [h1] at hsp; cases hsp
              simp [st1, nextBShift, hsp, hbs0]; omega
            · have heq1 : (st.posPar + lpar + 1) % 2 = 1 := Nat.eq_of_beq_eq_true hsp
              simp [st1, nextBShift, hsp]; omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          rw [hbsh_r k' c24' r' e' hk]
          simp only [st1, List.take_succ_cons, expandTemplate, List.flatMap_cons, List.length_append]
          cases r' <;> simp <;> omega

private lemma flatMap_getElem_of_item {α : Type*} (f : α → List ℕ) :
    ∀ (T : List α) (k : ℕ) (it : α) (j : ℕ) (y : ℕ),
      T[k]? = some it → (f it)[j]? = some y →
      (T.flatMap f)[((T.take k).flatMap f).length + j]? = some y
  | [], _, _, _, _, hk, _ => by simp at hk
  | a :: rest, 0, it, j, y, hk, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.flatMap_cons]
    have hjlt : j < (f a).length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
    rw [List.getElem?_append_left hjlt]; exact hj
  | a :: rest, k + 1, it, j, y, hk, hj => by
    simp only [List.getElem?_cons_succ] at hk
    have ih := flatMap_getElem_of_item f rest k it j y hk hj
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact ih

private lemma mem_expandItem_blk_iff {n0 c24 : ℕ} {P₀ P₁ : List ℕ} {rev ext : Bool} {y : ℕ}
    (hp0 : ValidPath n0 1 (endVal n0) P₀)
    (hp1 : ValidPath (n0 + 1) 1 (endVal (n0 + 1)) P₁) :
    y ∈ expandItem P₀ P₁ (.blk c24 rev ext) ↔
      ∃ x ∈ (if ext then P₁ else P₀),
        (EvenIdx (if ext then P₁ else P₀) x ∧ y = 49 * x + c24 - 24) ∨
        (¬ EvenIdx (if ext then P₁ else P₀) x ∧ y = 49 * x + 24 - c24) := by
  set P := if ext then P₁ else P₀
  have hPnd : P.Nodup := by cases ext <;> [exact hp0.nodup; exact hp1.nodup]
  have hmem_rev : y ∈ expandItem P₀ P₁ (.blk c24 rev ext) ↔ y ∈ mapBlock c24 P true := by
    cases rev <;> simp [expandItem, P]
  rw [hmem_rev, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [mapBlock_getElem?] at hj
    cases hPj : P[j]? with
    | none => rw [hPj] at hj; cases hj
    | some x =>
      rw [hPj] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      refine ⟨x, List.mem_of_getElem? hPj, ?_⟩
      have hev := evenIdx_iff_of_getElem? hPnd hPj
      by_cases hj2 : j % 2 = 0
      · simp only [hj2, ↓reduceIte] at hj
        exact Or.inl ⟨hev.mpr hj2, hj.symm⟩
      · simp only [hj2] at hj
        exact Or.inr ⟨fun h => hj2 (hev.mp h), hj.symm⟩
  · rintro ⟨x, hx, hy⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    refine ⟨j, ?_⟩
    rw [mapBlock_getElem?, hj]
    simp only [Option.map_some, Option.some.injEq]
    have hev := evenIdx_iff_of_getElem? hPnd hj
    rcases hy with ⟨hevP, rfl⟩ | ⟨hnevP, rfl⟩
    · have hj2 : j % 2 = 0 := hev.mp hevP
      simp [hj2]
    · have hj2 : ¬ (j % 2 = 0) := fun h => hnevP (hev.mpr h)
      simp [hj2]

private lemma flatMap_nodup_of_disjoint {α : Type*} (f : α → List ℕ) :
    ∀ (T : List α),
      (∀ it ∈ T, (f it).Nodup) →
      (∀ (i j : ℕ) (a b : α), i < j → T[i]? = some a → T[j]? = some b → ∀ y, y ∈ f a → y ∉ f b) →
      (T.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: rest, hnd, hdisj => by
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd a List.mem_cons_self, flatMap_nodup_of_disjoint f rest
      (fun x hx => hnd x (List.mem_cons_of_mem a hx))
      (fun i j x y hij hi hj => hdisj (i + 1) (j + 1) x y (by omega) (by simpa using hi) (by simpa using hj)), ?_⟩
    intro y hya z hzr hyz
    subst hyz
    rw [List.mem_flatMap] at hzr
    obtain ⟨b, hb, hyb⟩ := hzr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
    exact hdisj 0 (j + 1) a b (Nat.zero_lt_succ j) rfl (by simpa using hj) y hya hyb

private lemma validPath_of_checkOneTemplate {n0 r ext w : ℕ} {P₀ P₁ : List ℕ}
    {T : List TItem} {sEv bSh : ℕ}
    (hr1 : 24 ≤ r) (hr2 : r ≤ 72) (hext : ext ≤ 1)
    (hp0 : ValidPath n0 1 (endVal n0) P₀)
    (hp1 : ValidPath (n0 + 1) 1 (endVal (n0 + 1)) P₁)
    (hpar : ∀ x, 1 ≤ x → x ≤ n0 → (EvenIdx P₀ x ↔ EvenIdx P₁ x))
    (hchk : checkOneTemplate r (n0 % 2) ext w = some (T, sEv, bSh)) :
    let L := expandTemplate P₀ P₁ T
    ValidPath (49 * n0 + r + ext) 1 (endVal (49 * n0 + r + ext)) L ∧
    (∀ y, 1 ≤ y → y ≤ 24 → (EvenIdx L y ↔ sEv.testBit y = true)) ∧
    (∀ y c24, 25 ≤ y → y ≤ 49 * n0 + r + ext →
      ((EvenIdx P₁ ((y + 24) / 49) ∧ c24 = (y + 24) % 49) ∨
       (¬ EvenIdx P₁ ((y + 24) / 49) ∧ c24 = 48 - (y + 24) % 49)) →
      (EvenIdx L y ↔ (EvenIdx P₁ ((y + 24) / 49) ↔ bSh.testBit c24 = false))) := by
  intro L
  simp only [checkOneTemplate] at hchk
  cases hdec : decodeTemplate 73 w <;> rw [hdec] at hchk <;> dsimp only at hchk
  · cases hchk
  rename_i T0
  cases hsc : scanItems (n0 % 2) T0 ⟨0, 0, 0, 0, 0, 0, 0⟩ <;> rw [hsc] at hchk <;> dsimp only at hchk
  · cases hchk
  rename_i st'
  cases hok : (Nat.beq st'.sMask (Nat.shiftLeft 1 25 - 2) &&
        Nat.beq st'.bMask (Nat.shiftLeft 1 49 - 1) &&
        Nat.beq st'.eMask (wantEMask r (n0 % 2) ext) &&
        match T0.getLast? with | some (.sing c) => Nat.beq c (endVal (49 * (n0 % 2) + r + ext)) | _ => false)
  · rw [hok] at hchk; cases hchk
  rw [hok] at hchk; dsimp only at hchk
  injection hchk with htuple
  injection htuple with hT0 hpair
  injection hpair with hsEv hbSh
  rcases hT0 with rfl; rcases hsEv with rfl; rcases hbSh with rfl
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hsMask_eq, hbMask_eq⟩, heMask_eq⟩, hlast_ok⟩ := hok
  have hsM : st'.sMask = Nat.shiftLeft 1 25 - 2 := Nat.eq_of_beq_eq_true hsMask_eq
  have hbM : st'.bMask = Nat.shiftLeft 1 49 - 1 := Nat.eq_of_beq_eq_true hbMask_eq
  have heM : st'.eMask = wantEMask r (n0 % 2) ext := Nat.eq_of_beq_eq_true heMask_eq
  have hvalT : ∀ it ∈ T0, itemValid it := decodeTemplate_valid 73 w T0 hdec
  obtain ⟨hchain, hstart, _, _, _, hs_u, hb_u, hsm_spec, hbm_spec, hem_spec, hsev_spec, hbsh_spec⟩ :=
    scanItems_spec hp0 hp1 T0 ⟨0, 0, 0, 0, 0, 0, 0⟩ st' hvalT (by decide)
      (fun _ _ => Nat.zero_testBit _) (fun _ _ => Nat.zero_testBit _) hsc
  have hextra : EvenIdx P₁ (n0 + 1) ↔ n0 % 2 = 0 := evenIdx_extra hp0 hp1 hpar
  have hsing_mem : ∀ c, .sing c ∈ T0 ↔ 1 ≤ c ∧ c ≤ 24 := by
    intro c
    have h1 := hsm_spec c
    rw [Nat.zero_testBit] at h1
    simp only [Bool.false_eq_true, false_or] at h1
    rw [← h1, hsM]
    change (Nat.shiftLeft 1 25 - Nat.shiftLeft 1 1).testBit c = true ↔ _
    rw [testBit_rangeMask 1 25 c (by omega), decide_eq_true_eq]
    omega
  have hblk_mem : ∀ c24, (∃ r' e', .blk c24 r' e' ∈ T0) ↔ c24 ≤ 48 := by
    intro c24
    have h1 := hbm_spec c24
    rw [Nat.zero_testBit] at h1
    simp only [Bool.false_eq_true, false_or] at h1
    rw [← h1, hbM]
    change (Nat.shiftLeft 1 49 - Nat.shiftLeft 1 0).testBit c24 = true ↔ _
    rw [testBit_rangeMask 0 49 c24 (by omega), decide_eq_true_eq]
    omega
  have hext_mem : ∀ c24, (∃ r', .blk c24 r' true ∈ T0) ↔
      (if n0 % 2 = 0 then c24 < r + ext - 24 else 73 - (r + ext) ≤ c24 ∧ c24 ≤ 48) := by
    intro c24
    have h1 := hem_spec c24
    rw [Nat.zero_testBit] at h1
    simp only [Bool.false_eq_true, false_or] at h1
    rw [← h1, heM]
    simp only [wantEMask]
    cases hnp : Nat.beq (n0 % 2) 0
    · have hne0 : n0 % 2 ≠ 0 := fun h0 => by rw [h0] at hnp; cases hnp
      simp only [hne0, ↓reduceIte]
      rw [testBit_rangeMask (73 - (r + ext)) 49 c24 (by omega), decide_eq_true_eq]
      omega
    · have heq0 : n0 % 2 = 0 := Nat.eq_of_beq_eq_true hnp
      simp only [heq0, ↓reduceIte]
      change (Nat.shiftLeft 1 (r + ext - 24) - Nat.shiftLeft 1 0).testBit c24 = true ↔ _
      rw [testBit_rangeMask 0 (r + ext - 24) c24 (by omega), decide_eq_true_eq]
      omega
  have hP_ev : ∀ (e : Bool) (x : ℕ), x ∈ (if e then P₁ else P₀) →
      (EvenIdx (if e then P₁ else P₀) x ↔ EvenIdx P₁ x) := by
    intro e x hx
    cases e with
    | true => exact Iff.rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have hxr := (hp0.mem_iff x).mp hx
      exact hpar x hxr.1 hxr.2
  have hblk_decode : ∀ (c24 : ℕ) (rev e : Bool) (y : ℕ),
      c24 ≤ 48 → y ∈ expandItem P₀ P₁ (.blk c24 rev e) →
      25 ≤ y ∧
      let x := (y + 24) / 49
      let d := (y + 24) % 49
      x ∈ (if e then P₁ else P₀) ∧
      ((EvenIdx P₁ x ∧ c24 = d) ∨ (¬ EvenIdx P₁ x ∧ c24 = 48 - d)) := by
    intro c24 rev e y hc hy
    obtain ⟨x, hx, hy_eq⟩ := (mem_expandItem_blk_iff hp0 hp1).mp hy
    have hxr : 1 ≤ x := by
      cases e <;> [exact ((hp0.mem_iff x).mp hx).1; exact ((hp1.mem_iff x).mp hx).1]
    have hev_iff := hP_ev e x hx
    rcases hy_eq with ⟨hevP, hy'⟩ | ⟨hnevP, hy'⟩
    · have hev1 : EvenIdx P₁ x := hev_iff.mp hevP
      have h25 : 25 ≤ y := by omega
      have hx_eq : (y + 24) / 49 = x := by omega
      have hd_eq : (y + 24) % 49 = c24 := by omega
      exact ⟨h25, by simpa [hx_eq] using hx, Or.inl ⟨hx_eq.symm ▸ hev1, hd_eq.symm⟩⟩
    · have hnev1 : ¬ EvenIdx P₁ x := fun h => hnevP (hev_iff.mpr h)
      have h25 : 25 ≤ y := by omega
      have hx_eq : (y + 24) / 49 = x := by omega
      have hd_eq : (y + 24) % 49 = 48 - c24 := by omega
      exact ⟨h25, by simpa [hx_eq] using hx, Or.inr ⟨hx_eq.symm ▸ hnev1, by omega⟩⟩
  have hL_nodup : L.Nodup := by
    apply flatMap_nodup_of_disjoint (expandItem P₀ P₁) T0
    · intro it hit
      cases it with
      | sing c => simp [expandItem]
      | blk c24 rev e =>
        have hc : c24 ≤ 48 := hvalT _ hit
        have hbase_nd : (mapBlock c24 (if e then P₁ else P₀) true).Nodup := by
          cases e
          · exact mapBlock_nodup hc hp0.nodup (fun x hx => ((hp0.mem_iff x).mp hx).1)
          · exact mapBlock_nodup hc hp1.nodup (fun x hx => ((hp1.mem_iff x).mp hx).1)
        cases rev <;> simpa [expandItem] using hbase_nd
    · intro i j a b hij hi hj y hya hyb
      have hva : itemValid a := hvalT a (List.mem_of_getElem? hi)
      have hvb : itemValid b := hvalT b (List.mem_of_getElem? hj)
      cases a with
      | sing ca =>
        simp only [expandItem, List.mem_singleton] at hya; rcases hya with rfl
        cases b with
        | sing cb =>
          simp only [expandItem, List.mem_singleton] at hyb; rcases hyb with rfl
          have := hs_u i j y hi hj; omega
        | blk cb rb eb =>
          have ⟨h25, _, _⟩ := hblk_decode cb rb eb y hvb hyb
          have := hva.2; omega
      | blk ca ra ea =>
        have ⟨h25a, _, hca⟩ := hblk_decode ca ra ea y hva hya
        cases b with
        | sing cb =>
          simp only [expandItem, List.mem_singleton] at hyb; subst hyb
          have := hvb.2; omega
        | blk cb rb eb =>
          have ⟨_, _, hcb⟩ := hblk_decode cb rb eb y hvb hyb
          have hceq : ca = cb := by
            rcases hca with ⟨h1, h1e⟩ | ⟨h1, h1e⟩ <;> rcases hcb with ⟨h2, h2e⟩ | ⟨h2, h2e⟩
            · omega
            · exact absurd h1 h2
            · exact absurd h2 h1
            · omega
          subst hceq
          have := hb_u i j ca ra rb ea eb hi hj; omega
  have hL_mem : ∀ y, y ∈ L ↔ 1 ≤ y ∧ y ≤ 49 * n0 + r + ext := by
    intro y
    rw [show y ∈ L ↔ ∃ it ∈ T0, y ∈ expandItem P₀ P₁ it from List.mem_flatMap]
    constructor
    · rintro ⟨it, hit, hy⟩
      have hvit := hvalT it hit
      cases it with
      | sing c =>
        simp only [expandItem, List.mem_singleton] at hy; subst hy
        have := hvit.1; have := hvit.2
        omega
      | blk c24 rev e =>
        have ⟨h25, hxm, hc_eq⟩ := hblk_decode c24 rev e y hvit hy
        set x := (y + 24) / 49
        set d := (y + 24) % 49
        have hy_rec : y = 49 * x + d - 24 := by omega
        have hd48 : d ≤ 48 := by omega
        cases e with
        | false =>
          have hxn : x ≤ n0 := ((hp0.mem_iff x).mp hxm).2
          omega
        | true =>
          have hxn1 : x ≤ n0 + 1 := ((hp1.mem_iff x).mp hxm).2
          by_cases hxeq : x = n0 + 1
          · have he1 : ∃ r', .blk c24 r' true ∈ T0 := ⟨rev, hit⟩
            have hc_rng := (hext_mem c24).mp he1
            rw [hxeq] at hc_eq
            by_cases hn0p : n0 % 2 = 0
            · have hev1 : EvenIdx P₁ (n0 + 1) := hextra.mpr hn0p
              rcases hc_eq with ⟨_, rfl⟩ | ⟨hnev, _⟩
              · simp only [hn0p, ↓reduceIte] at hc_rng; omega
              · exact absurd hev1 hnev
            · have hnev1 : ¬ EvenIdx P₁ (n0 + 1) := fun h => hn0p (hextra.mp h)
              rcases hc_eq with ⟨hev, _⟩ | ⟨_, rfl⟩
              · exact absurd hev hnev1
              · simp only [hn0p, ↓reduceIte] at hc_rng; omega
          · omega
    · rintro ⟨hy1, hy2⟩
      by_cases hy24 : y ≤ 24
      · exact ⟨.sing y, (hsing_mem y).mpr ⟨hy1, hy24⟩, by simp [expandItem]⟩
      · set x := (y + 24) / 49
        set d := (y + 24) % 49
        have hy_rec : y = 49 * x + d - 24 := by omega
        have hx1 : 1 ≤ x := by omega
        have hd48 : d ≤ 48 := by omega
        have hmk : ∀ (c24 : ℕ), c24 ≤ 48 →
            ((EvenIdx P₁ x ∧ c24 = d) ∨ (¬ EvenIdx P₁ x ∧ c24 = 48 - d)) →
            ∃ it ∈ T0, y ∈ expandItem P₀ P₁ it := by
          intro c24 hc48 hcd
          by_cases hxn : x ≤ n0
          · obtain ⟨rev, e, hmemT⟩ := (hblk_mem c24).mpr hc48
            refine ⟨.blk c24 rev e, hmemT, ?_⟩
            rw [mem_expandItem_blk_iff hp0 hp1]
            have hxP : x ∈ (if e then P₁ else P₀) := by
              cases e <;> [exact (hp0.mem_iff x).mpr ⟨hx1, hxn⟩; exact (hp1.mem_iff x).mpr ⟨hx1, by omega⟩]
            refine ⟨x, hxP, ?_⟩
            rcases hcd with ⟨hev1, rfl⟩ | ⟨hnev1, rfl⟩
            · exact Or.inl ⟨(hP_ev e x hxP).mpr hev1, by omega⟩
            · exact Or.inr ⟨fun h => hnev1 ((hP_ev e x hxP).mp h), by omega⟩
          · have hxeq : x = n0 + 1 := by omega
            have hd_lim : d < r + ext - 24 := by omega
            have hc_cond : (if n0 % 2 = 0 then c24 < r + ext - 24 else 73 - (r + ext) ≤ c24 ∧ c24 ≤ 48) := by
              by_cases hn0p : n0 % 2 = 0
              · have hev1 : EvenIdx P₁ x := hxeq ▸ (hextra.mpr hn0p)
                rcases hcd with ⟨_, rfl⟩ | ⟨hnev, _⟩
                · simp [hn0p]; omega
                · exact absurd hev1 hnev
              · have hnev1 : ¬ EvenIdx P₁ x := fun h => hn0p (hextra.mp (hxeq ▸ h))
                rcases hcd with ⟨hev, _⟩ | ⟨_, rfl⟩
                · exact absurd hev hnev1
                · simp [hn0p]; omega
            obtain ⟨rev, hmemT⟩ := (hext_mem c24).mpr hc_cond
            refine ⟨.blk c24 rev true, hmemT, ?_⟩
            rw [mem_expandItem_blk_iff hp0 hp1]
            refine ⟨x, (hp1.mem_iff x).mpr ⟨hx1, by omega⟩, ?_⟩
            rcases hcd with ⟨hev1, rfl⟩ | ⟨hnev1, rfl⟩
            · exact Or.inl ⟨hev1, by omega⟩
            · exact Or.inr ⟨hnev1, by omega⟩
        by_cases hev : EvenIdx P₁ x
        · exact hmk d hd48 (Or.inl ⟨hev, rfl⟩)
        · exact hmk (48 - d) (by omega) (Or.inr ⟨hev, rfl⟩)
  have hT_ne : T0 ≠ [] := by
    intro h0; have : .sing 1 ∈ T0 := (hsing_mem 1).mpr ⟨by omega, by omega⟩
    rw [h0] at this; simp at this
  have hL_head : L.head? = some 1 := by
    cases hT : T0 with
    | nil => exact absurd hT hT_ne
    | cons it rest =>
      have hit1 : it = .sing 1 := hstart rfl it (by rw [hT]; rfl)
      subst hit1
      simp [L, expandTemplate, hT, expandItem]
  have hL_last : L.getLast? = some (endVal (49 * n0 + r + ext)) := by
    cases hlastT : T0.getLast? with
    | none => rw [hlastT] at hlast_ok; cases hlast_ok
    | some it =>
      rw [hlastT] at hlast_ok
      cases it with
      | blk _ _ _ => cases hlast_ok
      | sing c =>
        have hc_eq : c = endVal (49 * (n0 % 2) + r + ext) := Nat.eq_of_beq_eq_true hlast_ok
        have hend_eq : endVal (49 * (n0 % 2) + r + ext) = endVal (49 * n0 + r + ext) := by
          simp only [endVal]
          have : (49 * (n0 % 2) + r + ext) % 2 = (49 * n0 + r + ext) % 2 := by omega
          rw [this]
        obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlastT
        have hL_eq : L = expandTemplate P₀ P₁ pre ++ [c] := by
          simp [L, expandTemplate, hpre, expandItem]
        rw [hL_eq, List.getLast?_concat, hc_eq, hend_eq]
  refine ⟨⟨hL_nodup, hL_mem, hL_head, hL_last, hchain⟩, ?_, ?_⟩
  · intro y hy1 hy24
    have hmemT : .sing y ∈ T0 := (hsing_mem y).mpr ⟨hy1, hy24⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmemT
    have hget : L[((T0.take k).flatMap (expandItem P₀ P₁)).length + 0]? = some y :=
      flatMap_getElem_of_item (expandItem P₀ P₁) T0 k (.sing y) 0 y hk rfl
    rw [evenIdx_iff_of_getElem? hL_nodup hget, hsev_spec k y hk]
    simp [expandTemplate]
  · intro y c24 hy25 hyhi hcd
    set x := (y + 24) / 49
    set d := (y + 24) % 49
    have hy_mem : y ∈ L := (hL_mem y).mpr ⟨by omega, hyhi⟩
    rw [show y ∈ L ↔ ∃ it ∈ T0, y ∈ expandItem P₀ P₁ it from List.mem_flatMap] at hy_mem
    obtain ⟨it, hit, hyit⟩ := hy_mem
    have hvit := hvalT it hit
    cases it with
    | sing cs =>
      simp only [expandItem, List.mem_singleton] at hyit; subst hyit
      have := hvit.2; omega
    | blk c24' rev e =>
      have ⟨_, hxm, hceq⟩ := hblk_decode c24' rev e y hvit hyit
      have hc_same : c24' = c24 := by
        rcases hceq with ⟨h1, h1e⟩ | ⟨h1, h1e⟩ <;> rcases hcd with ⟨h2, h2e⟩ | ⟨h2, h2e⟩
        · omega
        · exact absurd h1 h2
        · exact absurd h2 h1
        · omega
      subst hc_same
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hit
      set P := if e then P₁ else P₀
      have hPnd : P.Nodup := by cases e <;> [exact hp0.nodup; exact hp1.nodup]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxm
      have hjlt : j < P.length := by
        by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
      have hbase_j : (mapBlock c24' P true)[j]? = some y := by
        rw [mapBlock_getElem?, hj]
        simp only [Option.map_some, Option.some.injEq]
        have hevP : EvenIdx P x ↔ j % 2 = 0 := evenIdx_iff_of_getElem? hPnd hj
        have hev1 : EvenIdx P₁ x ↔ j % 2 = 0 := (hP_ev e x hxm).symm.trans hevP
        rcases hcd with ⟨h1, h1e⟩ | ⟨h1, h1e⟩
        · have hj2 : j % 2 = 0 := hev1.mp h1
          simp only [hj2, ↓reduceIte]
          omega
        · have hj2 : ¬ (j % 2 = 0) := fun h => h1 (hev1.mpr h)
          simp only [hj2, eq_iff_iff, iff_true, ↓reduceIte]
          omega
      have hitem_pos : ∃ j', (expandItem P₀ P₁ (.blk c24' rev e))[j']? = some y ∧
          j' = if rev then P.length - 1 - j else j := by
        cases rev with
        | false => exact ⟨j, by simpa [expandItem, P] using hbase_j, rfl⟩
        | true =>
          let j' := P.length - 1 - j
          have hblen : (mapBlock c24' P true).length = P.length := mapBlock_length c24' P true
          have hj'lt : j' < (mapBlock c24' P true).reverse.length := by simp [j', hblen]; omega
          refine ⟨j', ?_, rfl⟩
          simp only [expandItem, ↓reduceIte]
          rw [List.getElem?_eq_getElem hj'lt, List.getElem_reverse]
          have hidx : (mapBlock c24' P true).length - 1 - j' = j := by omega
          rw [List.getElem?_eq_getElem (by omega : j < (mapBlock c24' P true).length)] at hbase_j
          simpa [hidx] using hbase_j
      obtain ⟨j', hj', hj'_eq⟩ := hitem_pos
      have hget := flatMap_getElem_of_item (expandItem P₀ P₁) T0 k (.blk c24' rev e) j' y hk hj'
      rw [evenIdx_iff_of_getElem? hL_nodup hget]
      have hsh := hbsh_spec k c24' rev e hk
      have hev1 : EvenIdx P₁ x ↔ j % 2 = 0 := (hP_ev e x hxm).symm.trans (evenIdx_iff_of_getElem? hPnd hj)
      have hitemlen : (expandItem P₀ P₁ (.blk c24' rev e)).length = P.length := by
        cases rev <;> simp [expandItem, P, mapBlock_length]
      have hP1 : 1 ≤ P.length := by omega
      set off := ((T0.take k).flatMap (expandItem P₀ P₁)).length
      have hsh' : st'.bShift.testBit c24' = false ↔
          ¬ (if !rev then off % 2 = 1 else (off + P.length + 1) % 2 = 1) := by
        rw [← Bool.not_eq_true, hsh]
        simp only [expandTemplate, Nat.zero_add, hitemlen]
        rfl
      rw [hsh', hev1, hj'_eq]
      cases rev <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

private lemma gerbicz_step {n0 r w0 w1 : ℕ}
    (hr1 : 24 ≤ r) (hr2 : r ≤ 72)
    (hmp : MatchedPair n0)
    (hchk : checkTemplatePair r (n0 % 2) w0 w1 = true) :
    MatchedPair (49 * n0 + r) := by
  obtain ⟨P₀, P₁, hp0, hp1, hpar⟩ := hmp
  simp only [checkTemplatePair] at hchk
  cases h0 : checkOneTemplate r (n0 % 2) 0 w0 <;> rw [h0] at hchk
  · cases hchk
  cases h1 : checkOneTemplate r (n0 % 2) 1 w1 <;> rw [h1] at hchk
  · cases hchk
  dsimp only at hchk
  rename_i r0 r1
  obtain ⟨T0, s0, b0⟩ := r0
  obtain ⟨T1, s1, b1⟩ := r1
  simp only [Bool.and_eq_true] at hchk
  have hs_eq : s0 = s1 := Nat.eq_of_beq_eq_true hchk.1
  have hb_eq : b0 = b1 := Nat.eq_of_beq_eq_true hchk.2
  obtain ⟨hvp0, hs0, hb0⟩ := validPath_of_checkOneTemplate hr1 hr2 (by omega) hp0 hp1 hpar h0
  obtain ⟨hvp1, hs1, hb1⟩ := validPath_of_checkOneTemplate hr1 hr2 (by omega) hp0 hp1 hpar h1
  refine ⟨expandTemplate P₀ P₁ T0, expandTemplate P₀ P₁ T1,
    by simpa using hvp0, by simpa using hvp1, ?_⟩
  intro y hy1 hyhi
  by_cases hy24 : y ≤ 24
  · rw [hs0 y hy1 hy24, hs1 y hy1 hy24, hs_eq]
  · set x := (y + 24) / 49
    set d := (y + 24) % 49
    by_cases hev : EvenIdx P₁ x
    · rw [hb0 y d (by omega) (by omega) (Or.inl ⟨hev, rfl⟩),
          hb1 y d (by omega) (by omega) (Or.inl ⟨hev, rfl⟩), hb_eq]
    · rw [hb0 y (48 - d) (by omega) (by omega) (Or.inr ⟨hev, rfl⟩),
          hb1 y (48 - d) (by omega) (by omega) (Or.inr ⟨hev, rfl⟩), hb_eq]

-- Auto-generated verified witness data for mo-119062
private def smallCycleData : List (Nat × Nat) := [
  (32,0x6030d0c18190b051f12071d1410091b160e02171a0a0f01081c15042011131e),
  (33,0x6030d0c18190b05141d07121f2110091b160e02171a0a0f01081c15042011131e),
  (34,0xc0d0301081c150f2202171a0a061e1311200405141d07121f2110091b160e0b1918),
  (35,0xc0d03161b0910211f12071d1405042011131e060a1a1702220f151c0801230e0b1918),
  (36,0x6131e2202171a0a0f0108112004151c240d0c18190b051410091b160e231d07121f2103),
  (37,0x801231d14050b19180c251b0910211f1207020e160306131e220f0a1a170d241c15042011),
  (38,0x1014050420110801231d07121f2103160e02221e13060a0f151c240d171a260b19180c251b09),
  (39,0x160306131e2202170d241c150f0108112004050b261a0a2719180c251b0907121f2110141d230e),
  (40,0x420110801231d14051f1207020e161b250c18280910210306131e220f0a27190b261a170d241c15)
]

private def smallPairData : List (Nat × Nat × Nat) := [
  (41,0x3160e231d1410211f120702170d241c150f221e0613112004050b261a0a2719180c251b0928290801,0x82928091b250c18190b261a0a272a07121f0504201113061e220f151c240d17020e16032110141d2301),
  (42,0x8112004151c240d0c251b0910211f12072a160306131e22020e231d14050b261a1729281819270a0f01,0x3160e021729281819272a07121f2110091b250c0d241c08112004152b06131e220f0a1a260b05141d2301),
  (43,0x321100907121f05141d230e0217292818190b261a0a272a161b250c0d241c08112004152b06131e220f01,0x81120040c0d241c152b261a0a272a161b252c141d230e0217292818190b051f12070910210306131e220f01),
  (44,0x8292818190b0e231d07121f2103062b261a1702221e13112004151c240d0c252c051410091b162a270a0f01,0x3211f12071d230e02221e062b15042011132d241c08292818190b261a170d0c252c051410091b162a270a0f01),
  (45,0x32110141d230e162a270a1a170d0c18190b262b061e131120042d241c150f220207121f052c251b0928290801,0x82928091b252c051f122e032110141d0702220f151c242d042011131e062b260b19180c0d171a0a272a160e2301),
  (46,0x82928091b252c05042011132d241c150f0a1a1702221e062b260b0e16030d0c1819272a071d1410211f122e2301,0x30d171a0a2719180c0420112f02220f151c242d131e062b260b0e162a071d232e121f211014052c251b0928290801),
  (47,0x30d0c251b162a271918280910211f052c141d232e1207020e0b262b06131e222f1120042d241c150f0a1a17290801,0x829171a0a0f151c242d0420112f221e13062b260b0e0207122e231d142c051f21030d0c251b162a2719182809103001),
  (48,0x8112004052c141030211f122e231d07091b250c182829170d03162a27190b0e022f221e06132d241c152b261a0a0f01,0x30d241c152b261a17292809071d232e121f213010142c05042d13061e222f020e0b19180c251b162a270a0f3120110801),
  (49,0x32e231d141030211f12072a161b09281819270a061e220f3120042d13112f020e0b052c250c0d241c152b261a17290801,0x829171a262b151c240d0c251b162a07121f320e0b052c141d232e0321301009281819270a061e22022f11132d0420310f01),
  (50,0x81c242d13061e220f3120112f02072a160e321f122e231d14052c251b09103021030d0c04152b260b19270a1a1729281801,0x3213010091b252c05141d232e121f320e162a07022f220f31201113061e330d0c182829171a0a27190b262b15042d241c0801),
  (51,0x32e1207091030211f320e231d142c050420310f152b060a1a260b19272a161b250c182829170d331e22022f11132d241c0801,0x81c242d13112f02221e330d1729281819272a161b250c0420310f152b060a1a260b052c141d3430100907122e03211f320e2301),
  (52,0x8292809072a161b252c0514103021030d241c15042d13112031331e062b261a17022f220f0a27190b0e321f122e231d340c1801,0x32130340c0d241c352f220f15042d131e33312011082928091014052c251b162a270a062b261a1702071d232e121f320e0b191801),
  (53,0x3213010092829081120310f0a1a262b06132d241c150405142c251b162a2719180c341d0702170d331e222f350b0e321f122e2301,0x829281819272a161b09103021030d331e062b260b352f220f312011132d241c150405142c250c341d0702171a0a362e121f320e2301),
  (54,0x81c242d13112031331e062b150405142c251b362e231d34301021030d0c1819272a160e321f12070928291702222f350b261a0a0f01,0x3211030341d232e361b252c1405042031331e132d241c152b060a0f220207121f320e162a2719180c0d17292809371a260b352f110801),
  (55,0x3160e321f122e231d14102130340c252c0504152b06131e330d172928091b360a0f312011081c242d371a260b352f2202072a27191801,0x81120310f0a362e121f320e231d1410092829170d331e13062b261a372d241c1504050b352f2202072a2719382c251b16032130340c1801),
  (56,0x8112f350b262b06132d371a0a272a07121f320e16032130341d232e361b250c0420310f151c240d331e2202172928091014052c38191801,0x321301014051f320e161b362e12072a270a06132d0420310f151c240d331e2202171a3709282908112f350b262b391819382c250c341d2301),
  (57,0x3162a07121f320e232e361b252c38081120310f0a271918392b06131e330d0c341d140504151c242d371a260b352f22021729280910213001,0x8382c250c0d242d371a260b0514102130341d230e321f1207392b063a2a16032e361b0928291702222f351c15042011131e33310f0a27191801),
  (58,0x8382c251b360a1a262b39182829170d242d3709102130340c042011131e33310f151c352f2202071d14050b19272a3a0603160e321f122e2301,0x3062b3918190b261a173a2a270a361b252c3808292809372d240d0c042011131e33310f151c352f2202071d3430211014053b160e321f122e2301),
  (59,0x32130100907122e230e321f05141d340c04151c350b19272a163b292818392b261a372d240d331e131120310f222f02173a060a361b252c380801,0x8382c251b360a061e131120040c341d14051f320e232e12070910302103163b29283c151c350b19272a3a17022f220f31330d242d371a262b391801),
  (60,0x8112031331e13062b153c042d241c350b261a370928293b1603211014051f320e022f220f0a361b252c3819272a3a170d0c183907122e231d343001,0x3211030341d232e1207020e321f05143d272a163b292818392b153c042d37091b360a0f222f351c240d0c252c38190b261a173a06131e333120110801),
  (61,0x3162a3a170d241c350b261a372d13060a273d3c28293b050420112f02221e33310f152b3907121f320e232e361b09102130341d142c250c1819380801,0x811200405142c3819180c251b362e121f320e231d343021100907392b151c240d03060a273d3c2829173a2a163b3e132d371a260b352f02221e33310f01),
  (62,0x81c352f112031331e133e3b29283c04050b261a1702220f152b3907122e230e321f2103063a2a161b360a273d141d34301009372d240d0c252c38191801,0x3062b390709372d240d331e133e02222f1120310f15043c28293b052c3819180c253f122e230e321f211030341d143d270a361b162a3a171a260b351c0801),
  (63,0x3213010142c38081120310f151c352f221e330d242d043c3d27190b262b39182809371a0a361b160e321f053b2917023e13063a2a07122e231d340c253f01,0x8382c253f12072a3a06133e020e321f0514103021032e231d340c042d241c352f221e330d17293b161b360a1a3709283c3d27190b262b150f31201140391801),
  (64,0x8112004151c352f22023e13061e33310f0a273d3c2809372d2440392b261a17293b161b362e231d340c0d0321301014050b0e321f12072a3a3f252c38191801,0x321301014050b352f22020e321f12071d340c1819273d3c2829170d242d13061e33310f0a1a37091b362e2341382c253f3a2a163b3e262b3940112004151c0801),
  (65,0x32130341d232e123f3a170d33310f153c3d2719384110142c250c0420112f22020e321f053b3e131e062b260b351c08292809072a161b360a1a372d2440391801,0x8293b3e131e062b260b351c153c280907020e321f05040c252c1410413819273d032130341d232e123f3a2a161b360a1a170d333120112f220f42372d2440391801),
  (66,0x81120042d133e261a3742221e060a273d03211030341d14050b19180c252c3841232e361b09283c152b3940241c352f02072a3a3f121f320e163b29170d33310f01,0x32e121f320e43211030340c1828091b360a061e2242371a263e132d042011083841231d07022f351c2440392b153c3d27190b05142c253f3a2a163b29170d33310f01),
  (67,0x32e36432110091b252c053b160e321f123f3a1729083841231d143d3c281839072a27190b351c152b261a0a06133e022f221e33310f42372d04201140240d0c343001,0x8293b05043c280910142c3841230e321f122e033d272a161b36432130341d07023e260b19180c253f3a171a0a06131e2242372d2440392b151c352f1120440d33310f01),
  (68,0x81c242d37091b252c3841232e03063a172928180c04053b162a27190b0e321f2143360a1a263e131e330d44352f0222420f31201140392b153c3d141030341d07123f01,0x33d3c281839401120310f4222022f35440d331e13062b1504051f320e0b19272a163b3e261a0a3643213010142c3841232e12071d34450c251b09372d241c0829173a3f01),
  (69,0x32143361b162a3a3f252c143d3c2809071d232e121f320e02171a263e3b29083841103034450c18394011131e062b151c242d3742222f35440d33312004050b19270a0f01,0x83841232e121f320e0217293b3e261a37420f0a062b151c242d1311403918283c3d27190b0504203133461e222f35440d0c45341d07091b36432103162a3a3f252c14103001),
  (70,0x83841231d072a3a0603161b252c143d3c15042d133e262b39401120440d241c350b053b29171a0a271918280937420f3133461e222f020e321f450c3430102143362e123f01,0x3063a2a0709281819270a1a37420f3133461e222f1140392b263e132d240d442004153c3d142c251b160e0217293b050b351c083841231d47321f450c3430102143362e123f01),
  (71,0x33d142c0504153c28180c34451f123f251b09071d47320e163b29081c354420310f42222f02173a2a270a062b394011133e261a372d240d331e460b193841232e364321103001,0x8293b160e43362e234138190b461e330d242d371a263e131140392b060a272a3a17022f22420f312044351c48091b253f12071d47321f45340c18283c1504052c143d0321103001),
  (72,0x8381918392b263e0222420f153c2829171a372d131e460b352f1140241c4831330d442004053b162a273d142c251b0907123f3a060a471d340c451f320e43362e03213010412301,0x32130340c451f320e43362e12071d234110142c251b09372d2440112f0222420f153c3d2719380849470a062b39182829171a263e131e460b351c4831330d442004053b162a3a3f01),
  (73,0x30d171a260b052c143d3c2818392b150f2242372d040c253f3a060a362e23413819272a161b4908293b3e022f3544203133461e131140241c48091021430e32471d07121f45343001,0x81c4809102143360a0f152b391819273d142c3841232e030d0c253f121f45341d47320e023e3b29283c04050b261a173a061e131140242d3742222f3544203133464a072a161b493001),
  (74,0x83841231d470a36432110142c253f3a171a4a2f35440d2440112031331e460b19273d3c151c4809372d04053b2928180c453430491b162a07392b263e1306032e121f320e0222420f01,0x30d2440392b263e13064b193841231d47491b162a07122e364321103034451f320e02173a3f250c182809481c153c042d3742222f4a1a0a273d142c053b2908112044350b461e33310f01),
  (75,0x33d142c251b09283c151c48310f42372d2440390702221e133e262b063a3f121f454b2e231d47320e0b050420112f35440d33464a1a17293b162a270a36432110413819180c3430490801,0x8491b250c34451f32471d07123f3a2a270a364321030d33464a1a17293b160e0b05042011133e262b061e22022f35444c2d37420f31480928183940241c153c3d142c38194b2e2341103001),
  (76,0x8382c253f3a17293b3e131e33464a1a260b194b450c042d4c44201140240d03062b391828093742222f351c48310f153c3d272a161b49470a3643211041232e1207020e321f05141d343001,0x3064b1938081c483120444c18392b260b352f221e33464a1a0a36432130341d07122e2341100928293b3e020e3247491b162a273d3c15044d173a3f252c14051f450c0d244011132d37420f01),
  (77,0x3162a3a3f122e361b493034454b19273d14051f320e43211041380811132d4c18283c04150f4222023e3b29174d2c250c0d442031331e460b352f4a073940241c4809371a262b060a471d2301,0x83841102130491b162a3a17293b3e020e321f054c183940242d131120440d0c253f12074a1a3709283c04150f42222f351c4831331e460b262b4e03060a471d34454b19273d142c4d43362e2301),
  (78,0x83841232e361b253f121f320e434d2c051410213049471d340c454b19272a3a172928184c440d331e13114039074a460b352f023e3b164e2b261a0a06033d3c151c242d04203148093742220f01,0x3163b052c4d430e32471d340c454b063a172928184c440d3331480937424e2b261a0a0f221e133e022f350b464a0739401120042d241c153c3d1410211f123f251b362e23414f2a27193808493001),
  (79,0x32e4b193808293b3e132d241c352f22024f4110142c4d173a060a273d3c2809483120114039184c440d331e464a1a37424e162a071d230e3247491b3643213034451f123f250c04050b262b150f01,0x81c244050293b3e132d374222024f4110141d34451f123f250c0d331e464a1a173a2a0739184c44352f1120314809283c3d270a0f152b260b05044d2c38194b06034e161b4947320e232e3643213001)
]

private def cp0N : Nat := 80
private def cp0Path : List Nat := [0x2e01200703902b00601303e02600b03504402001104005001403d03c02802903b01600304e04203701a01703a03f001,0x4503401d04703201f02103004901b03604304d00400502c02500c01804c02d02400d03301e04604a02f02200200e023,0x801c01504f02a02700a00f03104800901004103801904b]
private def chunk0Steps : List Nat := [
  0x3404c01202202e032fff001029ffe01603301802900a047043ffe,0x5047033fff038ffe00100801401703f03f00c03a001ffe,0x4803204203401efff01104b03703bffe001035010035032043001ffe,0x3503902704bfff03e00c04e034,0x2c04a01a006026fff001035,0x31011051fff03a04001404a02c,0xc04204cfff00b011031,0x53fff03800c008,0x4001a00cfff04903501d029035ffe00102c01601f003001ffe,0x5300d02f009fff01e00803c018,0x4e00602e018056fff049025,0x3502103b05301103bfff008038048ffe001059052031002032001ffe,
  0x4a044026010fff01f02f,0x5903500904504b03dfff016ffe00101301c05600100d014008050055ffe,0x2601001c00e02000cfff01701d025001ffe001015048001056056ffe,0x1027fff020,0x44004048fff001,0x1027031037fff05a038010004044,0x5a05403201c00a044fff05900b04d001,0x103f05f035fff006024010004012ffe00f02505e00fffe,0x2c03a05afff02704f001ffe04e05302e039059005005ffe,0x103f04b035fff00402c,0x3804203601202efff06105b04701903fffe01f02a06101a04803e060056ffe,0xb051053057041fff02005604effe00101b002021001001021021001ffe,
  0xe05c03202afff00302fffe00103d05004f05f02f030001ffe,0x4702f035017065fff05e03c,0x6403c020fff03705503b,0x5103905901704ffff02201803c064,0x5603800cfff01101fffe01c00504100b03101204c04c05f008008ffe,0x1103b02b01bfff04e06400a06800effe00104805806703e025001ffe,0x4a042034fff04b007,0x7029065fff03c040ffe01d00a01d05300c04affe,0x1e01803400afff045019,0x2d035005fff022,0x2c006052fff069,0x1f037fff06c05e00207002effe02303400703a06e06f03c047061ffe,
  0x7005603e012fff04f05906d061001ffe05e04303000402502506104202cffe,0x105700dfff,0x38050fff00b03b,0x6503d063033001fff010ffe05a03200d01d01402cffe,0x56076072066fff039ffe06700602b06306206204f028016ffe,0x106b05704b067041fff06401cffe00102704601a033077001ffe,0x3606a06efff04304b01b06f,0x6306d00d029063079071fff02e05e04a050036,0x2a03001605003afff003007001ffe04d06001003205b05400200206806c06cffe,0x105104d061025fff03e072,0x20078070022074fff047025057,0x2f003023043fff05807406affe06a01902d020020ffe,
  0x1a07801202efff07505702f,0x1305302706bfff03602c01c030,0x6c00a046fff053001,0x1053fff07c02c04c008,0x8038028fff001,0x101d00ffff05606e,0x7afff05d029041007,0x6307b05ffff00404400e,0x805802cfff073023001,0x103b02f049027fff06c01e038,0x2c00405e040030020fff061009041ffe05b07305504404affe,0xf05b02f05bfff04e070016,
  0x1601e026fff06d05b00f,0xf04302d039fff068030,0x2c044fff031015067047ffe04703a01807700103403402804cffe,0x7502f037033fff06c052040076ffe031008017048070070023015032ffe,0x6006efff04f083037,0x6d06502f04907104bfff048060,0x8608cfff04b00f07b,0x2f04506ffff01c06a08004a02effe04f01304c08508fffe,0x46082074058014fff015001ffe08e02a06704e07502fffe,0x103f01bfff006030038,0x1000800e048fff06d01d06101105504d,0x8f04f091067fff00c00a042ffe04206f04600a05000e01cffe,
  0x2002c03207606205efff01703b05f,0x3300b067013041fff05803403c04cffe00106207500d078001ffe,0x5e02806003cfff09503707d02b,0x1f081087069fff08206a08a01c05e,0x2c01cfff03f025039,0x67057065fff03e07a02c,0x3e086024088fff01304b,0x1089061fff06c02804affe001020093001073073067067ffe,0x2c03402206e07e006fff,0x19013001025fff066080ffe080009071008070070038009050ffe,0x2e04e028fff04302d01f001,0x102d01bfff06204609204002a,
  0x80018006fff063031081001,0x1017045fff,0x5a00201a0120a2fff07f017001,0x1fff05a,0x2406c02c04a01a01600afff039,0x6f037043095fff03809a03c044,0x5404209c03efff03908b06f,0x8f063005fff00805601e026,0x5c010006fff003,0x305b069037fff08809a,0xe080fff0890a7037ffe075004053094016087ffe,0x4ffff092002038,
  0x2a08afff08d015001ffe00101507e06d001ffe,0x10a7fff0a008a02a,0x2afff0510a7001,0x1017011079091fff08000608e,0x22014fff03b0270630a5,0xa7055079fff0360660aa,0x98fff0390af0a7,0x37001011fff09c050,0x6e0660acfff007055069001,0x10a900ffff06e,0x9e0a8044fff099007,0x7fff02804e0b0,
  0x6807afff0650ad02d069,0x4103308d049fff04e072,0x8001e084fff04702d001ffe01200e003052087007ffe,0x104109303ffff0900a801e080,0x90072094052fff03304b09d01700fffe014074099014017017ffe,0xf01703dfff024092,0x6609404809c016fff05b0b109d001,0x10b301dfff00605c,0x9c088082022008fff0290bf02f00f,0x2908504307f03dfff0be09c,0xa402e0a40b6018fff0bb0150050390ad001,0x10a5071fff0940b4026066ffe06606a07001307c073ffe,
  0x4403e06605e0c4fff001,0x107d01f047083fff046,0x26fff07508d047,0x6b0bd065011013fff044080026,0x4a0140c8048fff05b001,0x108d0ad0870b5fff016,0x2208202604607afff02507f00b0a1,0x9b07105f0570abfff0520c6,0xc6058fff07509508f,0x6506b0490570b3fff0ac0c6,0x180ac032fff04d09f05b001,0x106f025fff074094,
  0x2c00c072fff005079001,0x108d03702bfff04002c,0x8a0ccfff0a10bd053,0x39079fff01e038086,0x5c0c00c401a062fff,0x3508b029fff05a032,0xba0b00d6fff07301d,0x2f0690d106501bfff00a034048072,0x8804601e0d4fff02b011001,0x100f061fff0aa0040d2080,0xbc0be07efff063019005001,0x1fff00204e026,
  0xa8098016fff0b3,0x7705b02709ffff0ac,0x3407c05c07c050fff08307109f,0x95fff010062070030,0x300680d00dafff0d3003,0x305d0d3fff022,0xdc060076fff08f0490a5,0x730170b10d9fff018090,0x9207405afff01302b073,0x950210cffff0de,0xce08007c0ac09cfff0c3001,0x10c50b3fff0a40260800ce,
  0x840a60100d0fff0bb09d,0x750650e3fff01a00603c0a0084,0x26068fff05d0e9037001,0x10e30d7fff0e002a012026,0xd80980a60ac0a8fff0a5,0x49043fff04208403c,0x3c0c2fff077069,0x390c5fff0da00cffe00c0e60010720f107dffe,0xae032006098fff077001,0x10090390affff074,0x5e0ec05afff0ad08908b,0x990010d9fff0aa032086,
  0x1a0260ea00608afff049001,0x108f057093fff088,0x3a0cc0f6086fff08305f06d055,0xdb035fff0b406203a,0xf002e044fff0e30350db,0xd061fff0aa0860ecffe0ca005093093037ffe,0x500600a0096fff0470b70050d7
]

private def cp1N : Nat := 255
private def cp1Path : List Nat := [0x8e01b0a90e705d0c40cc07803105f0650bc0ad0740d00e905b0a509f0610c008400c0d50e40ac03502f011040050001,0x4106809802c07d0a405c0850bf06201703a0a70590eb0f90070390a801c0080880e10af0320ce0760330910b302e036,0xb500f0d209702d0d30e603b0550ef0ca0c60a307e02b0f604e09306d0b404c04409d0f300d09c0f40f007904b05e083,0x8d0b70b206f00a0860230a108002909b0f500b00e0f20770890200e00d906b0b604a0d709208f0da0df0b10b80690db,0x100140950fb0050dc0dd08c00404d0d40e503c01504f05a0870090bb02609e04302101f0450ff06a09608b0b90b0094,0x2406c0750340900190180280d80490300f10c803805805107306e0560530710700540250fc0bd0640600a00810e80d1,0xe203f0a207f0c50cb0ee01206707a0160630be0ab09904807c0ed0130060fa0ea0a601e0720f702a0d60e301d0470fd,0x30de06607b0c90c701a0370aa09a0cf0c10f80ec0cd0c303d02708204202205708a0ba0460fe0020c203e0520ae]
private def chunk1Steps : List Nat := [
  0xd90050ab0c7fff04a0f40ca,0x5601806e0ccfff0d7033ffe0660410200cb0ec045ffe,0xf10b5053075fff0e0ffe04f01209b05007b078ffe,0xd20d8fff0f100502d,0x830ff0a1fff0f00520a2,0x2c048044fff05701b083,0x9f01b043091fff0c406209e0ca0d0,0xea0a40c203c0dcfff02910109f,0xa50050e7065fff0f8,0x880ec014066fff0d108f,0xd70e3fff0ac0d8038,0xfc07c0c205efff0c30bb005045,
  0x8f02d0d7fff0500900ce,0xb608efff07f0a502f015,0x1507d1090b5fff0e8044022,0x22084fff0f9077015,0x150590ad067fff01c088,0xc20540cc074fff0910a9083039045,0xa30bb0210a9fff03c0c60f202a,0x220ae0a0fff09b0a3049001,0x10250c1fff0b40d2110,0x18008028066fff0330b910d,0xcf0430fb10bfff0720d80ae018,0x3c034010fff0df02707bffe0ae048098082099ffe,
  0x430f902b06d041fff0a209a0220b6,0xbc0a60800dc044fff,0xa108b02f06b0abfff06e0bc,0x5a09c060fff05b0ad0a3015,0x151130ed109085fff0d003a,0x6e0b8032fff0ed0bb,0x3f10b099019fff,0x7a0980800a4fff075015,0x1510302b09905ffff028056114,0x8210a0b2fff08d091,0x670fb053fff1040ae082,0xf806e08208afff0a7105015,
  0x150bd0e70f10fbfff0680560a8,0x8c070fff0fb03b0cf07bffe00105f0aa001ffe,0x5d0bb0db115fff03408808c,0x260500be02afff013025079,0x10100f00509ffff07a1041000e0,0xd8124116fff0c9,0xbd0e70170f50c3fff0c6024122,0xac0b20e20f6fff1070810c1,0xe708f11f061fff0d80ac,0x5210407807e0dcfff001,0x10a3117fff09c050106,0xcc02200e10afff0cf12b,
  0x6f0830ff029fff0a00cc,0x9806c02a0b8fff06f,0xc1025015fff0ec098,0x800e60d4fff0070190090bb,0x8904f0330abfff0700e6080,0x10e078096fff0c103304f,0x950ed03b0a3fff056ffe0e7006038119ffe,0x11e0d0058fff00700f03b,0x11b017fff06604a06e,0xe8128118074fff135,0xd50d70ad0f1057fff1060a0,0xd405607a0de0dafff10b11b,
  0xcf0ab051fff040114,0x700de0860f4008fff0150b1001,0x11270c50fdfff1240c0,0x10e124fff04f0f5,0x12bfff0840ba0c611a,0xc213007cfff0970a9059001,0x104b0650c10f1fff02e00a0a8,0x3c0700f2060fff01f009,0x91290bf0a5fff0ae07003c,0x3c0540befff12d009,0x901f0490cbfff056,0xfa0da00c030fff09b101009,
  0x90c10b500bfff032,0x13a1140c00bc0ecfff0f3001,0x1031fff07a01a,0xb00600a40eafff015005,0x508f11ffff13e0f6126,0xac11407afff08f005,0x503bfff13e,0x520940ca0ce01afff0c709509f,0x55113093fff12e084072,0x4812808e146fff07d02b,0x14f115029059fff022076,0xd2132fff133001ffe00110209604a001ffe,
  0x11370c3fff0400b8,0x46040fff001,0x104109f0990e7fff12e,0x740ae052fff0d914b079,0x139fff0ee0fe07001c,0x1c070104fff13d13b,0xe9127153fff06608804001affe0a70f4034001074ffe,0x1540140fe0defff0a50e9,0x39107fff0c60d2,0x9c07605afff0f90f5,0xcd065159fff0a013c0bc09c,0x15814c0f412e14afff11f0bd04b035,
  0x350390edfff1280ee0c00d4,0x9800809610cfff,0x4506901f0eb0e5fff0541400f2098,0xbe0ecfff007091,0x10f121fff0841280be,0x11a134004fff105099001,0x10cf15dfff,0xe4054fff0f710d001,0x1fff04009a,0xd803608efff0250a70b3,0x12f1570ff0e9fff10401c1420d2,0x156130108fff10908d151ffe15c0ff0b3142110ffe,
  0x1530c7073039fff156,0x15616afff039119153,0x710ad00510bfff0080a4,0xd00d8020fff0f908d,0x6d041fff0d60d80d0,0x16e0f6fff001005,0xcb07f031035fff15e09a06c,0x160fff057,0x15510b0dbfff00a07c,0xb800a146fff0a110b155,0x93095163fff0ce0ea,0xe009008a074fff01b0210f7,
  0xeb0a9fff116,0x6c10406a048fff02b,0x2b13f15f147075fff1100e6,0x38034fff0990b5,0x89001029fff10005a10a,0xce008fff0fb11509d,0xc9039099fff130110,0x1720961060b8010fff03d149001,0x10fffff0b60801520e2,0x1a07602411cfff1330d5,0x3315f00514d16dfff106176006,0x700b203efff16302312f,
  0xff0510f3fff0560c607803c,0x660300a80b4fff013,0x1314f18117f0e7fff0a0136,0x10a09e12805c0a6fff175021,0x2112110dfff0dc112082,0x17404e0f0fff001,0x110b07bfff056174,0x108fff09f,0x11b135fff0a2026,0xd80f80bafff00910d,0x10f0090c7095fff0a40ac18618a,0x168078064fff0bb11d,
  0x1011670cb0effff0cc11411e,0xf40ac16403a098fff01118d,0x1311d17307ffff0ec086,0x164140fff16f0ff001,0x117708d0c9fff17e164,0x6c11a0ee0220aefff08d177001,0x10b114dfff172,0x12c08e120fff023133,0x85097175fff16a136,0xd0104fff031085,0x470230eb125fff154158,0x1600281500a4fff169047ffe0620a8163121062ffe,
  0x2f0cf155fff0421860f2014,0x140e21440eafff0d304f02f,0x5307304d043fff0e402e,0x2e0b6fff0bd0d3081,0x15509f195fff0d608e0fa184ffe14f08b09313c13c07b0e70c2ffe,0xf6110190014fff001,0x109f185fff0d21100f6,0x6003c18c0aafff007047051021,0x1850cb127fff16412c,0xf612e0b6fff091,0x9119f16bfff0ac1a20f6,0x1060d20a8fff0dd15d,
  0x19503ffff10c008,0x10202c004fff0d3001,0x114700bfff0740f0,0x2e15c170fff01d14f0d9,0x5d05712bfff19c0fc11808e,0x10a054160fff08b029145,0x3917b0d1fff03209410a,0x16a1a817efff18d08b05f,0xdb11f14d031fff0ac00610a16a,0x1300c20d4074fff071143189,0x5507b0510f9fff0680e8128130,0x7818a00a078fff08d001,
  0x10bf0070ebfff07016a078,0x815c1a6184fff01b16b,0x1750610030bbfff,0x15213007afff161121001,0x1fff15e,0x1a804a1640a8fff113175,0x17f0bd0711affff18e0721a8,0xce18afff16518f0e1,0x7104f18ffff19e1ae,0x1b005e0ae0a4fff1b7,0xc50c9191131fff16a076122,0x820c40ba06cfff1610c5,
  0x12b03d0e3117fff184,0x8000202e18efff1a30d9,0xe7027169fff0b2144,0x9802a014100032fff0b9175121001,0x10910f7fff06a1620e8,0xb611e09afff0cb1a9,0x590c10cf045115fff076,0x1b4110fff0470df08d,0x1750db0d1077043fff0561660761b4,0x7608811c0b0fff18f077085,0x4107f06702714bfff0660dc,0x2e0960541c4fff17d08d,
  0x1b10fd13b08bfff1a20fe0e81c6,0x1401441a21c8fff1110fd1b1,0x1030970ef13513dfff1c00640a6,0x280b2fff1a70e1001,0x1049fff1c41960e2,0x9a1260e0fff0c9,0xa10b90d5fff09806203c,0xb20d81400a4fff193165001,0x1133049fff00402c142,0x5204c0cc144fff1110f3191,0x1a115b177fff16e0ee,0x1060c20ca0f4fff0cf18d12f001,
  0x111d019061fff0d2180008,0x80e0174138fff0fd001,0x11d503700dfff0f418a,0x18c130fff1d11bf013,0x13125fff1d2096,0x8417e0be190fff001,0x10951cb0b1fff062,0xb407c192086fff1a703918b,0xaf1c10e9009fff02e0c4,0xe615e04efff0090b9,0xc50010cb09ffff0220f8
]

private def cp2N : Nat := 482
private def cp2Path : List Nat := [0xd50e41c01190a008110f1950dc13510b08503f15106804117819810c0d81cc0740f514b0990d01701691e01e10c3001,0x1a41000b912b08e01b10613a1d600e08210e0ab0191771621ae03600a00608a15a11702d13c05416513f0a509f0421cf,0xc21af0911800101a91a00710d31d101309617b15e0e210201f19a07708918811c0050bf18100f03103313610a0af015,0x4701d19c13d10308d15714d0c417c1281490200e01910800e91bb0560cb14609e11b0c90f00f40501c114f0f10530ce,0x5a1b719214712a0660de13310d0d70921df0611580110ef1220971da03718206202e0b31be0260bb0ae1631ad06407d,0x8318e02b1b905816102f1b515b17e01205205718d0840400e11c304e0031411301101c90480b81011a31a606b0b618a,0x15d11405506f1a21a703d12c0e505f1850340751cb1450cc0ed1240c00f911815908b1860eb15508f1b10f311e1531bd,0xc106004912002400d1371d900b0351dc16d16c0d40bc06515411d1bc02809c0a811107f0450ff1721d71391381d800c,0x1b619305116817119f0a114312e03b0c514c1c40ad1641401d001407c0c80381311a80981790170790870bd0fc1150cf,0x1ca07619b13e1d21070dd1940ac1c518418c00404d0431a10180e81290671aa16617319d1ac09417d15c1b403018905b,0x1ba1561831211500690db19607b0a611312d0b706a17a15f1121c70aa09a0f60730d116f04a0fa0ea0161ce1421970da,0x12314e0f20c714a1271b203218715211f00203e1d306d0b404c0f814802108803c1081090b01900291671e20f702a18f,0x17f03a12f0b518b0591b802c0251bf0b21321de16b16e0d207201e1c604b1990781c801c05d0e70a909b04619e0a20ee,0x441cd0a405c1341a506c0fd1741d510408c0951ab0c607e0a31160fb0be0631dd0070390700901b01601440cd0ec125,0x270ba0d60e30860230fe1db00913b1050df0b10931261b305e0e601a17606e0221c204f11a0ca07a16a0a709d1d4175,0x80d9]
private def chunk2Steps : List Nat := [
  0x8c19e0bafff03b1650811bd,0x149fff1741d0,0xfe18e084fff04307f,0x1411a50edfff19a14e07e1d4,0x15805007afff02b141,0x2ffff0ae010086,0x1a8080094104fff16703b,0x3b1b3fff19414a,0x7402cfff1db0ed025,0x2514319118bfff1c008e,0x3e052010fff03d001,0x101903908dfff024,
  0xc166052fff14d063151,0x1b9157fff0e000c,0xc16e1b4042fff19f0fd089,0x471910b91b5fff1ec1a4,0x1d6104008098fff0c5047,0xe31a1189fff174138034,0x341de152fff1450e3,0x8315f18907dfff140164,0x14c0e60fc00efff10f083,0x115065fff01e048152,0x201c6fff12f001,0x10d1199fff18c04e,
  0x1e01901dcfff0990330f7,0x1a1151fff10e1be,0xd60681f6fff17b1470a9,0x1230e508706dfff10e080148,0x16e19409c020fff16f123,0x1cdfff114004038,0x4c02e09a1ee12efff001,0x10951f1fff01002e04c,0x8207a026fff095001,0x10ef00bfff0660d21f2,0x1c0044156fff15f001,0x113ffff114022,
  0x3818e1a6200fff0c71070071b3,0x14f0cf1f5fff0c411c1cc1d2,0xe61ba00c1a4fff,0x6f0d90f90b3fff1ae08e,0x1201aa004198fff0c504d057,0xcf1af1491adfff0041aa120,0x1ec06a0a6fff01d017065,0x13f11ffff,0x3a028fff1ed175097,0x1a307ffff16c0cc08a,0x1be0aafff10509b1e1,0x18d18307b0d5fff02417c1e4,
  0x81b81ccfff1a9025001,0x11251effff156016,0xea188136204fff0d5,0x109051023fff09208c,0x1f41360b6018fff109,0x14f05d025fff00e1c009c,0x16a0f820a1e6fff1fb,0x750991d91731cdfff1ca04c0e4,0x20c0601a0fff0bb017,0x1705b1d30fbfff0e00fa03020c,0x2181ea1ae0a8120fff0c1,0xa706704d037fff1cc218,
  0x1d4150fff13d02f005017,0x412091f90dffff11a196194ffe1c90550aa209209ffe,0x2181b604803cfff0ad001,0x10fd177fff06a0a2112,0x12220401cfff199043,0x1451bbfff08c13a11a,0x1e40e01e012afff1b90d1,0x19b0531cd0c7fff0bc1e4,0x760f00ce0d2fff133,0x1e521b073fff1fc200,0x1d80de0400a8fff11f001,0x11cd0cdfff1f21c003a,
  0x961101080fc02cfff187,0x1bf13521f159fff0b80c6,0x1f21be2060d2fff0cd,0x1210c7fff14c046,0x1ca1621c0fff0411ef,0x7f1e50e715dfff0b60d8190,0x21e18afff1a710511f,0x4919d15bfff0fc012,0x12fff19d049,0xc5019137fff1ac220,0xa21b81de08afff17d0f5001,0x111707d0a1fff082,
  0x7a1281ba102fff0290c9,0x1a92010eb0adfff02a222,0x2241a61fc1f0fff19b01f0af,0x751e50511abfff1f613e,0x10c1441d0fff057097075,0x1231251b1fff19609c130,0x1bc04014c044fff1fd1d7,0x1f911704d0ddfff2181b81f2,0xe81a6036174fff069025213,0xa918b0dd0e5fff0161da1180d4,0x1701d0208fff19d,0x22711ffff0ac110170,
  0x1a82021aa072fff14b189,0xcd061fff0461e6,0x8c0f40660defff07107b,0xe70a1211fff0d60720b0,0x1dc16efff0c10431cf,0x149123093fff1e21541dc,0x1381da140fff1050e9,0x1591bd05f1b3fff0ee088,0x14e1d21920f2fff1611f3,0x15b02518b1fffff1a60de,0x1d00ba006018fff0d10610a1,0x1bb0cdfff03c1940f2,
  0xb417c080fff20f0bf001,0x11d70a9fff10a2401740b4,0x18410218efff02f0ed,0x1a51711ad1b91c5fff1521e406a,0x6a0fc2301c6fff111,0x8f07ffff20203e1d0,0x1ac0c40ae0a0fff08f1ef001,0x113523ffff0160b0138,0x9e1b620cfff15f0f9001,0x101f11ffff0f6028166,0x13e00a142236fff181,0xef00118f13bfff1ee00e,
  0xf0fff1610e30ef,0xd11790f7fff0fc206054,0x7e0be11c130fff04f025,0x25151059fff18c0840d4,0x9806a19e1bafff1ed057001,0x10ddfff22c098,0x560ce0d4028fff1a513b,0x15d1f7077207fff0ca0be,0x25624617c1fcfff0ab1ad,0xcf22f241061fff0f222e,0x18a07c204fff1f7087,0x2331b1191fff0f012a17e,
  0x1441761c6fff225197,0x1eb153137fff0ce1d6172,0x1880980eefff,0xa71f90950e1fff20a06a252,0x25406a15efff0db1af11b,0xf90a9fff0e6160,0x1b203e1b802cfff0dd17d253,0x1df00f115089fff,0x13c12211cfff04f173,0x670e7263fff1b4230054,0x2213013e21afff25f01904b,0x19f1a7025fff26a0c6022,
  0x221f211c23cfff0f325b,0x1390e11f9fff19a064034,0x341ec170226fff0dd1eb155,0x1bf17718d1e3fff14a034,0x1a8186012fff0e50cf1bf,0x1cb14bfff0341220f2,0xda22a0841c8fff1df,0x9b201143fff17e0da,0xda266fff20109b,0x9b10dfff12c0da,0x24c18000efff15f09b,0x2192290bbfff12a0b0,
  0x14010a20820cfff07f183,0x25b0b103bfff14a076042,0x6c1ce03805cfff129049071,0x5327d1f7fff0ca03e1aa,0x9223010efff0cd173,0x21d14ffff0e8274092,0x920f61a6fff21f14f21d,0x24d0e9191fff0ae,0xae0e2254fff1f9,0x93fff0060e20ae,0x22e1501ba1b2fff05f161153,0x1b7229035fff07611214020e,
  0x10c1cc224fff1031971b7,0x1e31f10c30ebfff1f4,0x3408c006fff19f2691e3,0xdb17f26b043fff0d827e158,0x10407e274fff03f189,0x2031451e3fff058050104,0x25a05207222efff0c1,0x1b71a308d1b5fff172,0x1d8224106fff225,0x1f325ffff0d424a1d8,0x192110fff1ab127,0x21d13127dfff218,
  0x20a2561b20b0fff02124b,0x6b1d3fff0ac11224c,0xda2400681a8fff295001,0x106d209fff256,0x721ca0701defff285255,0x1eb07b1b3fff1ac1060c4074,0x94188fff065045,0x4511d0a506bfff26a0aa,0xa2090210fff183,0x199107129fff0360260a2,0xb210828e27cfff0b9157,0x1cd04b193029fff2001f0,
  0x230fff26110312f,0xd91851d31c1fff07c,0x7c0eefff1550cd,0xfd1532370adfff08413c082,0x8227cfff2690fd,0xf7119213fff07c,0x2500241be25cfff27309f0fd,0x2890950bb033fff02e2241f2,0x4018a03afff1950c3,0x28d03ffff206016090,0x6a292228fff221255,0x195013037fff01e0c206a,
  0x14e20c04cfff1c110521f,0x18d0451d3fff1ac23414e,0x9615a18afff17707d,0x7d11ffff162106,0x186180184fff101261,0x5b053149fff1f022c1b2,0xac0901ce10afff1ff173,0xf50291b5fff0da0ac,0x1b21ba208fff0b507b,0x2132ab1bb25bfff0780e21d8,0x2a02282001cefff21f0c5,0x1f724f13ffff1d0094,
  0x941b4236fff28b25b,0x15f1dd1c1043fff1fa0c2098,0x1e420e164fff11926f,0x2131e3185263fff1d218a,0x2429813411afff0310191dd,0x990630fb013fff1302b0062,0xce16a2a4fff08b261165,0x2bf26b1811fbfff05e,0x5e1ca296fff199,0x18727b249fff2b822c,0x1960da00afff0591b1,0x1551db0b3fff19a196,
  0x1a0258264fff24b037299,0x28dfff16a150010,0x3e032004fff10b0d7,0xdd2a303d023fff02c16a,0x1ae1ecfff1a716b0ab,0x9f1e914dfff02a036,0x27c02000efff1f3199,0xb320b06ffff168,0xec03c23a12efff0bd,0x18f1c9fff02e17c,0x2cc2c0174fff,0x1d71f51011b1fff2061aa0d0,
  0xa4068152fff1650a71d7,0x14f0472abfff27024a,0x2882aefff085,0x8510f193fff,0x7602efff1df05b2c9,0x22f259181001fff2bc29a1ea,0x2640da10efff0af103,0x1a90af157fff0f80de1ae,0x1901dc040fff0d3069,0xc9179295fff0ac17411c,0x1221e614cfff1c5001,0x11990ddfff02004e,
  0x1e401220e266fff1811fb001
]

private def cp3N : Nat := 735
private def cp3Path : List Nat := [0x1a921805918b0b525b26e0a20ee1231b61931461ca23600a0862c304d0432961ee0521172aa1da0972791c801c008001,0x23c10d2b418d08410c1982290e705d1e30c12882410cf1d51af2510f804c16d2932c604a1c71fa28a0bf21a2af151068,0x11300e1ab0950d416c2941f00810a02702590802c91bb0e90d009920b1792c80111332cd28c1352140901b01602a0004,0xf71e216710a03a2370d920028417c0140502c01010b80292170f92501341a52df0310200e00b02d41f515426d0dc1fd,0x29c1642200511ef0ea01610b1991772ca04614a0f607329d1a40402d00790301892b809124805c1e425d1a304108328d,0x1f904722a19714227f2da1aa06720a1b71921472b905711200f20206f23500b2992301912b02a91db0fe0022d71290e8,0x14e27311112f1750cb0352db0e605e21317119f07229e1e60be04226226715a0b72221de13228f23a0d62ae09b0a9078,0x15808c18527b10910803c0880bc0652742550bb0ae13628b2ce17301d19c13d2471022bf1c518415508f2ba20f1b20f2,0x2be1030660de2a619b2260b310624328608a0df2312100610182c12980b11f31ce2322971691702901f407d0a426c038,0x1d81ac2d80ac1940dd10703d1a71a221f1e11e006021102f2421ff1c204f0d22770621820372d90ab16621e22319e01b,0x1042bd05305624e0fb21526f06a14f27203220e1f215722d11c1bd15311e2660aa09a23f1c118827820c1b524b139138,0x582810230a11181590102610af2d503b0c507f29123806c12422521c16813c2852441401d01f111f26507400502c245,0x7a16a0a709d2071ba18f2710d81cc04501f2521ae2d60eb25e01302d0f411d1bc20517f2c204e25612e21b269260161,0x1c30e11900541ec2dd0e41000212830c617a1cf0d516b2191e70bd0871ea29a22f11a02a27a05f21202e2762531312cf,0x1e1261b32d10f00c914815c17d0940fc1152ac21d2240ec1ed1d422c1951440cd0c321605b24902814128018020423d,0x18c0852c42950ef0ca03623b09e2ab11615b0892870c217e0f314d0c40f525427514c1c40ad26319d0a30060db1c92bb,0x980d116f0751cb14515f2a122807c0c817812c0e526400d01701a1f70e22a206e1762cb0b912b1e529f0711a00191f8,0x26a1d71720ff24a05a18a2b71490701a11a82580f11e81d913713a1d626b03902b2461fb1c604b28e1f60e303e1d32b1,0x2401c01191271e929b22e1d209f02524c08d2bc1050b406d09308e2820c71dd2a706915023400c15d22719a0772d2007,0x15e17b2091b82cc0441cd23318e0b21bf2c513b07e29216e0762d312d25708210e1631ad0641dc2a82211281b10c0289,0x25c0ed0cc27d2dc16513f0a52a42b514b2390d72ad09c0a82680091871521be11b15606318120323e03320d1b41251eb,0x151fc11405502424d27c2081b91200492c70fa24f0221222de1a625a12a0ba0272b210f16225f01203f201183121048,0x30fd1741301100342a51df09227e0260da0b606b2061430ce2b62a30a61fe18608b0962b31d10d313e07b19622b]
private def chunk3Steps : List Nat := [
  0x1067187fff1181121b8,0x9e1c611a2c4fff001,0x10530c7fff01801a,0x3e1e6020fff05b29b,0x27904f267fff15a1dc274,0x2b62c0fff2b113b279,0x17d1b5255239fff03e,0x2c20c40d802efff2d7073057,0x1c10b713ffff10a026128,0x1a019a15efff001,0x119d0391bdfff1a826604c,0xba1200962cafff23f0b32cf,
  0x1e92850dffff1160ec0240ba,0x2520dc02afff001,0x1129fff24a27a,0x2c4fff2570ed233001,0x116ffff25e134,0x2881a80dcfff2dd1d7,0x2c9163fff2ea170,0x9c19afff16b23f081,0xd72e1fff0d207c09c,0x13e11624e0b4fff117,0x1411ab057fff04c11a,0x25e08e292fff22b14b,
  0x17d0012a5091fff17e1aa,0x11a0ee1e8fff0f3119,0x1ff22f1bd1cbfff16e19c,0x2941a01acfff2131ff,0xdf1d1fff0c21d6,0x23c26e2b2fff11b1970b1,0x570d50671d9fff0f604e0a8,0x16022c200fff021057,0x22529b0bdfff1060da,0x2d417c23afff15721b,0x26b0e718b1a7fff2d6,0x248074fff26d,
  0x1e71c90ebfff21e22a12e,0x1d4280202fff0dd1e7,0x1ad039081fff1d0,0x132114172212fff0131ab,0x1692b70b1fff0d41fe,0x74302256fff0b9001,0x1227fff01403c,0x5e0542be224fff1b31ff063,0x971f52e3fff05602c074,0x1e60f2fff2d1211,0x2707923bfff1ec020,0x202dc0a8fff2510f5,
  0x6d17d0a324dfff0760b81c8,0x1d01cc188fff071001,0x12d50b326dfff0142bc,0xac134132fff0d1045,0x1712d5127fff29200e292,0x1d80160c8004fff171,0x27911f221fff2241680a2,0x2c405017cfff1a713b,0x2f70cb017fff2621582c4,0x19a24623cfff0e12f7,0x1011312f1fff1fe1f8,0x1822c81a01ecfff21d1fb031,
  0x3124b153fff1ca1d4,0x1961f41b2fff06926d,0x1171f11c3fff1c0,0x31424629c010fff1e708721d,0x1fb10b2e9fff0b822a,0x841bcfff139001,0x11c10e5fff05c316,0x661d02a8162fff2c122f001,0x1021101fff10608a,0x3021a6180fff29f27d001,0x10452f5fff128198,0x274304004120fff17b001,
  0x10e5fff20c2a21a0,0x27c1f2302fff04f01d001,0x1091283fff142160,0x1e825a24afff161091001,0x1115251fff2362a82782e6,0x1362d817822cfff1e52a72b1,0xad11f1072b5fff080180,0x1622b2078fff2c132b0ad,0x1c71c504929bfff0362d2162,0xe2254036fff0cb31d,0x1f729712ffff2340e2,0x2dcfff1fb2fb001,
  0x11fd26bfff292,0x11013c1c4fff25f2e5,0x1cd0670b9fff264,0x2520e00281eefff16127926d,0x15b12d035fff22c1cc120,0x30e2b2062fff1e3001,0x10032ed1391f5fff2ca1ca2fc,0x15c1f8048fff16908b,0x2a11ad1a3fff2c82d21b8,0x1a40e62c2fff105,0x10b15d1f9fff1fe04a102,0x1101381b4270fff195231001,
  0x12a12b1fff194110,0x15c1e02d004cfff,0x4d0572bdfff22630e316,0x2a21d0152fff2a92bf,0x2f511bfff1c41b0198,0x7e2542100f0fff2f9157001,0x1021271fff,0x22c2201320d2fff1e7313,0x2ab1d70cffff19c26a1b0,0x2e8066014fff2c3033,0x852d71d117bfff346264110,0xa8fff2bf01d,
  0xe10c7003fff0a22661ce,0x238334fff037,0x3709b2ff0a7fff1e2,0x30c15e31828cfff32d001,0x12c506bfff1ca21601a,0x2b2194032220fff05102710d,0x1273171c106ffff2cc,0xfe1de10efff34700b001,0x12e1fff0a40fe,0x1c2a417afff005001,0x12b1fff22e312,0xe6198126fff1e526d195,
  0x325189fff04e3320c8,0x22a24e062fff07704500b,0xb349287fff05a318026,0x136036fff09b17f,0x1f121b28dfff25417a0a4,0xa429e23c18afff2cb,0x1e5275fff2bc294,0x33623228017afff07b26f001,0x10a7fff02e30c354,0x7610c2ecfff251001,0x11e90ff33ffff0b8274,0x32e1881bafff0d3,
  0x307077147fff25c11e,0x10a002122fff007099307,0x28d35920914ffff188,0x36011e2a2fff143201001,0x11ed243fff3260902e6,0x22621815a2c6fff059,0x5917f33b2d1fff2761dc220,0x194268fff2b9223,0x3552e9fff098150074,0x7430c08afff1cd1cb239,0x1fb3250df123fff3420f8,0x2b81defff08b1351fb,
  0x1690e71cffff17a1ba074,0x742a0fff1e7,0x1f508729f08ffff296254,0xb0124fff285059,0x59087fff34a238094,0x11e2c20b833afff001,0x10591b9fff22e,0xf60d00a8136fff24f209001,0x132f279fff2542340f6,0x25a304250278fff32d,0x2390ff2e5fff14805202c,0x3760280e6190fff0af2652a9,
  0x3232672a1fff364018376,0x37832c328fff015373,0x1d2912e7fff13c,0x1361d225e01afff1c71450c1,0x18b28f14bfff21413e,0x13e1b235cfff3291c5,0x37291091fff22401c136,0xa231c18afff1b9005,0x50d928b227fff11033237e,0x882a01b62aafff1a91bf,0x22d11707d267fff1cc230,0x2ea13409628efff333,
  0x255fff3541c0,0x1c033afff2f1217,0x375113323009fff18e254,0xfa150024fff2832f1069,0x183203245359fff2fc0e8,0x33626001c1d0fff05b0511ab,0x31717dfff24e,0x308364fff183137335,0x2571f1fff2c038a,0x114206040fff257,0x2fb2c333bfff19a1da152,0x152162fff1632df383,
  0x12b33f1effff0d2244102,0x21e2de2f40aafff12b,0x33919306f0dbfff1f431e2a6,0x2f62fe144fff1d92a7339,0x1790b50e3fff2860ce196,0x2ea20e114fff283339,0x25728d193fff160056,0x364020196fff19723d,0x17d1e1fff348360,0x38c0da2fe0d0fff1e117d,0x23702137bfff20c396,0x39c1aa32afff1b7393251,
  0x29d06dfff0be17e0d6,0x8612e1dc386fff2b9281,0x379251145323fff13611c,0x2ca1b22f2fff29d005,0x523b0af331fff1f41de,0x3e1b437cfff1f30a9,0x16f13320ffff1e0,0x376278374fff11f285309,0x1a314134bfff142396282,0x13826a37afff05937f,0x812ff35dfff1de138,0x13827efff243081,
  0x1fd05d1f9fff070296138,0x1461e41c0fff34f,0x32f0070b73a5fff32404c146,0x35033412efff0a9161,0x1e31a1fff1a6210,0x2f83040581b0fff25f0e7,0x2d337f1dffff3a40960ee,0x2203561e4fff1fd379347,0x2e527f123fff12e368248,0x386372fff22b33f,0x1f535511dfff1c8,0x2d60de116126fff0b92f535b,
  0x11104501b35ffff29c388,0x33214e320fff21d,0x9d05d269013fff0901ba17e,0x142fff1ed,0x1853b3fff0680d0142,0xaa21834e360fff03d06d,0x37137927310dfff,0x10e1b8188fff3b5,0x2d12d91cb073fff0ca28c,0x7814a2e8252fff005,0x5151123323fff1b2252024,0x3982941c4fff1cb2ed2a5,
  0x24b27dfff2f022c,0x15c0782befff20b38d,0x2b72c915ffff0a415c,0x21831afff22927b,0x18f2d1fff1900160f8,0xe41903981aefff21d001,0x13153a7fff1703300e4,0x1b232a304040fff2ef175,0x3812dffff1120d0,0x2a428626a1c0fff009381,0x531bf0bf32bfff39e3ca240,0x4c0420d6fff3cb0f52ad,
  0x1e7009149fff12e192256,0x3802d8234228fff26b001,0x114f2d3fff04c174,0x1bc0a60c6fff0a3021311,0x7b085211fff0121b2064,0x3680d20e6fff2033b9,0x2ef309137fff18c178,0xd61acfff16f19907b,0x7b0ab131fff2c83c2,0x6427814201cfff299105,0x20123f185fff3d2196,0x5225efff31f003,
  0x32f10e135dfff1a20fa31c,0x2c428e3bcfff1111eb001,0x11433d5fff0d6076,0x2f80723c6fff0e3,0xcb22f125fff05a2f8,0x2940342742d2fff293001,0x123ffff21a17a2b0,0x31c2163c8fff3513cb00d,0xd04924dfff3c60d4,0x983623d4fff1f3261
]

private def cp4N : Nat := 997
private def cp4Path : List Nat := [0x3a824905b1893402191e73292c83c903734d1c314d37c0c52fc25d1e405c2151ac1d83810c02892401c0350341143001,0x28a1fa1c704a3b60ce2b633b1060632760d336e09227e37331e1f23b223f1c12c304d3b315d00c2341503c0231328099,0x3480f93d01d422c1950dc0dd1943352bc1053c437500f13528c36511f2652f41d51af2510f83d11d333d21c0f411d367,0x283210df1611e821838c18418c1f831816c2942353bc08533c2b52a40a513f1652dc27d09317e0f31b12103e12b02a9,0x16d3172da3b71ed15c17d1931b612318138f07129f22a3c703910b3be2d312d25708210e1631ad0640bd38426d1541bc,0x1dd2a70690db0063431cd3d73621ae25201f0c203e3c21e20f728d0bc08800803834c1383d80ac2d80e90d001133804c,0x2fa08a18715233235f0621de2a619b32e01b2be1033c607b0492c70fa24f02202f31a37708928705207231237f3ba007,0xcc2f52640e53e405d2ec0d536c28513c1680a919714227f20539f2f22ff39206e0731fe3a63931c63030fd04737a0c7,0xc637b14e27311110028417c30807c2282a12b83391900543ac38d0b406d3543e50e42dd1ec36d01717920b399130174,0x6731d0e33a125013403534f2a20e23a205e21317119f2e509f3613302290e739d39c0252b410d23c0042a02b91470ca,0x1a32e10e01603242cd1330de3221ee2120fe2862430963ab1f90782982c10180911533bd08410c19817812c08d2171aa,0x32623320e3e301d1732110600192f71091082f808c0b81881513bf00234734a0b63ce0323520ae3d61831561ba20709d,0x30218238e21626e2eb19904b2fe2f31d613a2c629323632309e23b28e1f63ae01325e2fb2f60cb37631b2d62831be11b,0x2e03113801d91373d90f00792d00f10c837908721d3d40b02d41f53643d51cf1412802d90ab3551bb20630a38726a2ef,0x8609b2ae0d600b30525427514c1c40ad2d71290e829c1642200511ef1d213e38b26611e3663d313d20c2780613600e1,0x13934b3462ab0d923703a30f20103f01233735a12a1160a319d2631213630213df13125339e39b17512f39a20a30600a,0x2441fd35c0a43e00202f026903b34913b05502432509c2ad1143b50cf3312c01013c82c90803c10c30f60ee35317624b,0x20d1b41250bf21a2af3421ce2322971693a70591101c93db0662e302d35733a2b73da0aa09a02a18f2710d81cc344140,0x14b2390d73ad1f71ca1463830be1e629e22b0150940303911c82793780c91482f93980ec3141fc1c52bf3d202e0d2277,0x31c23d2041803903012581a81a136f3ca1da2aa11732a22f29a1ea15f1451cb07516f0a22e21a221f1e12600442cc3c5,0x15e17b2093070ba0272b210f16225f07a2cf1b508b0b92cb04533f1d10401a429d03c30d24c3a516b2952c43cd0742d5,0x18a14f2722e73aa05624e0fb1a91a02e406527437d1070b234e2a319e32b01e2bb1860eb3de2b333e18b18527b2de1eb,0x27c2081b91200c40f521b3891d01f136801c2242a51df2211280682a82b10983a924802916710a27a05f2ea26f06a05a,0x36a1a625a39713228f23a31f2d207719a22707d1f42901703a02f12680a83dc0ed25c0483b80090bb3452ac1150fc24d,0xb525b01617a0973690582813701591180a13201f03b400d0d407014915b2e630b38626b2ee3a339602b18e3cb07601a,0x11936b1a52df03103323e20335629b22e3c319633335e12611a3272ca04614a1271e93bb15532f2c217f15a0b72223cf,0x1242251db16e29207e3821d71720ff24a1773e212e25604e33635b0e62db31612b1e51dc33435d1b32d12882413b0050,0xa73591b71220ef3953a42003100b11f31912302993581b81583711130d10103b13883092e819c3740cd1442fd39406c,0x2ce1fb24631303608e28224710204226226738a3af2421ff1c204f37211205732d1573b923829107f19237e04329616a,0x11c00501403d1a72593000c11e316621e2230810a02702e91e02610af3511bf20206f3150340901b031906b00e13628b,0x30e0f21b220f2ba08f0da0260532bd10424502c18d3cc2c532c0951ab2553042ed26c38530c1bd0830410233dd21422d,0x30a60ea2260b3]
private def chunk4Steps : List Nat := [
  0xab1772a917bfff2e21fe,0x36629e168fff0ab,0x3292df061fff35629e,0x35e2cc17405efff003,0x334f04912d2c5fff0162e4,0xd43281f2fff2e7219,0x11b02f141fff27c1660a8,0x36830a2a6fff0ad29f3a7,0x231275129195fff1de0f6,0x278054fff3670d5001,0x13dbfff2e63e619c,0x1fa070086194fff35f23f,
  0x2032910d3fff0261be020,0x20fff0592cf0ad,0x7510b291fff35837a216,0x2d233205e3eafff32f199,0x34122f049323fff020,0x201041cafff3570f5,0x973d3051fff0c00303c4,0xfc0cc31efff3e3001,0x10e11e7fff0fc,0x1c262306fff3a5203349,0x35b11b2edfff1a405614e,0x19e0c41d2fff157125,
  0x1df2ed0f50a7fff02e09c,0x196142284fff1a93e9,0x95185fff1380561d2,0x39a0e6098fff189285001,0x12f7129fff10a30035e,0x11822efff04d001,0x10bf27dfff30a0b2,0xfe3e617afff04d,0x4d28919dfff210182,0x1000f00e0fff02f0c104d,0x2b322107dfff1743de,0x3e00c0162fff31b05b,
  0x10319d09b2e5fff38a30e01c,0x1c09a036fff2511eb,0x16d3cd1d72e7fff0120f401c,0x1100461befff3d13cf,0x2170753a73abfff1243f6,0x15a1e63b81d0fff029341,0x2831dd04ffff22010037c,0x9e3b021c386fff2a50d1001,0x13c1fff3f001209e,0x8e2cafff3d5,0x1433792cd395fff0ec1423a6,0x1b0038142fff33d345001,
  0x1263037fff32e350,0x7e2e20b8fff1e93bb025,0x25083027fff3c2204,0x2121f423afff40901d,0x1d2b738b0cbfff142174,0xfe2eafff3af2b701d,0x1d2bd2e3fff05e1da12a,0x1104143e4fff12b,0xff2f73011d7fff27a2d00e4,0x31413a3a03d0fff3c1161001,0x14072edfff07438e326,0x29e0de0fe294fff28b,
  0x1f92592d5063fff0fe0de29e,0x3ba0c0fff0433c50e1,0x1151d7081fff2e20b2,0x1e03a2116024fff0ff055297,0x22118706dfff41e1e0,0xda102280fff3df361001,0x10a5fff3a43f00b4,0x26e164328fff30f001,0x1171319fff0983bc,0x238fff13533b3ed,0x20305f1e9fff14a35232e,0x40813efff2490a7001,
  0x12b541bfff378224,0x3ac03429601afff16f291,0x3eb201243fff19c17c304,0x29a2b840afff231279,0x39f3fffff35030e2f6,0x1801c0212fff04532d,0x20f285fff13006a19e,0x310318282fff249281,0x2ef1753472dbfff310,0x3981aafff15913f389,0x23d23f28dfff2642da390,0x2242ca194fff,
  0x19529f387fff220386224,0x33afff1dd125,0x37339105d24bfff3081d6,0x22a104332fff19d373,0x3ab1c71a73a7fff,0x1e284fff35525f001,0x1fff25a3e638e,0x2fa20626004afff2d5,0x27540d017fff4381040d6,0x24837cfff12120d,0x2c115908ffff08a1e8248,0x100026fff0db3fd,
  0xf1b9151fff00c1f8,0x410176418fff08d075,0x7508d2ad2d1fff332264410,0x2e0334fff11b,0x42d0ff38dfff140276,0x2fc2f229606cfff34f055075,0x125fff0c23680c82a6,0xdc26e0c2fff0c90d72c5,0x26f0e11f5fff15009e,0x9e0c4204fff1db3f3,0x10d26b3edfff0dc0c409e,0x23c2f2444fff19f001,
  0x1075251fff0501e80da,0x33c1f2fff14d0ad2bb,0x2673890b9fff3b413c,0x22a186366fff15d1c5001,0x112d32bfff1b2100054,0x40236010cfff05115125b,0x13b36dfff394094402,0x404094162372fff3091bb,0x45528315dfff2aa068,0x6818cfff34b10f,0x1ff011275fff0f42fa23a,0xb0156238fff21f17d,
  0x591b525ffff0320b0,0x2e43ba230fff2cd0a538d,0x1ad2a71e7fff4580f00b8,0xfe1bc41a046fff001,0x11f1431fff08437c,0x21cfff3630c119f,0x13b1433ebfff0f42f811a,0x108140026fff33700f001,0x13052e1333fff2e4,0x4161842defff077001,0x11c1fff1da342416,0xf63fa0b4fff0bd011001,
  0x13cb08f109fff09617e0f6,0x3542c029efff2573cb001,0x10b3375fff0e40ac,0x2340320380defff0db18b,0xc9067127fff2b6406,0x2ee26428efff18b007001,0x11a5fff3b6230,0x8c29227235efff21934f,0x45502906f39bfff03c19a426,0x4182282c2fff3a7,0x3050010bbfff25a3d8382,0x1e433a3e2fff001,
  0x100b029fff2ce,0x2ca11a2e8fff417101001,0x11bdfff08e2ca,0x2901e4100fff2bb12f001,0x11fd42ffff32a136,0x14c3cafff1010eb001,0x126512725ffff45044c12e,0x35c3de354fff265001,0x107b02b299fff202004,0x4303342e2fff27d319,0x30f20d4793ddfff03012e,0x2ae23c3980fefff2cd001,
  0x12f512b339fff136288,0x154046174fff07f42f001,0x14350e3fff26c18c012,0x34e2122a206afff2af0ff,0x1450ab061fff02222e2f6,0x1140e4fff28f18b001,0x143d05bfff236074,0x1ca43a2e61fafff199001,0x13d32df48331bfff38a428,0xbe300058fff433441077,0x5500bfff1e02922cc,0x22241606afff0ad365,
  0x1d923d30528b139fff2ec,0xdc46e164fff0cb2df,0x403fff16647e2c8,0x3184082221d0fff163409,0x2250ed103fff2a442043c,0x17c39233cfff2a30f7,0x10f3e93bbfff0de0c6,0x22c0361fa338fff36b055,0x31b2a535bfff1883f0,0x30e0a4fff25940d341,0x18d263fff2021da,0x2c044647efff20138b,
  0x7f33ffff258032,0x322724202c0fff4250cd,0x2970ddfff1b62d4,0x46e06c05afff2bb05b,0x6d2f7399fff1b014c,0x2760403e01b2fff27335f249,0x673791a50dbfff37a276,0x40c13239225cfff47d485,0x4693e12effff03c032,0x3227844afff26544934f,0x17123f43bfff45e26025c,0x2d447426afff125,
  0x1251d31abfff31c1a4,0x20e02a1dcfff15505d249,0x11b291043fff0b83101fe,0xb63e82f0468fff047,0x471c128d2cf2d9fff18a348,0x1dc178fff27947b,0xef22f099fff28c39e1b21dc,0x3ac27801633afff0f336d,0x3970393e3fff1363ac,0x4102a64a0fff06f0d31ab,0x45f3f7fff0e0322410,0x4123240e0fff343,
  0x1d71ff1a1fff2182a0,0x2f6116108fff44b03949f,0x4a103941bfff0982c026a,0x26c2c21300d0fff4a1,0x29b225fff06e226,0x1ae3440d6fff48b29b,0x1a52d9477fff4840e42b2,0x29046a35e24afff16f,0x22d219245fff1d445a0ea,0xba09e0cefff2f9453337,0x1dd171fff47648a0be,0x4b233e0ae088fff43d265001,
  0x128b42d337fff3522e02f0,0x34841e058fff1f729b,0x3bb3a50e7fff19c492336,0xb0092264fff,0x2173c11471b3fff3c4410,0x340482fff0dd3d52c1,0x3713732234bffff48e190,0x1420903483d6fff16d26d,0x411057267fff41a266,0x28c38afff2dd18d111001,0x1fff0ca0ec,0x42e12019c006fff245,
  0x417437309371fff46a2c8022,0x22162fff2d1397,0x3630333e314ffff3dc220,0x4a21423e0a0fff0cf115,0x3c33ff38ffff3fc,0x1fa1062c443cfff31137d,0x1c1077fff1dc2343f2,0x3f40d01defff47f277,0x1692d73b14b3fff3e83f6,0x3da18afff0b7087,0x8716b2f3fff1003d8,0x29a21a498fff0974651fb,
  0x3510e13e3fff474180,0x3781783b0fff0192c5133,0x1c11a34bffff498162,0x46c39408a3aefff4b94b3,0x2a707b18bfff2ae086,0x26afff2a7043333,0x4973c54bbfff2a2082308,0x49637239e26efff493001,0x1045061fff33c454,0x1362e84d4398fff1cb431493,0x3bd241fff4b00b0134,0x2c400405e104fff3993bd,
  0x14d2ab0d7fff05a39a,0x3da214320fff0f532f,0x3ef3c1fff0760103da,0x44e128162fff413,0x1371193effff302,0x1d625840efff011331,0x26704b0fdfff1f80a434a,0x1cc31a274fff3bb1b3349
]

private def cp5N : Nat := 1257
private def cp5Path : List Nat := [0x1d613a2c647342e05624e08b2be47b36e0d34861ba20700a06f4a14c03293681f11d038921b0f514b4592380a1023001,0x27806101833140807c3084e11b031906b00e1364233c610345619b01e2bb1860eb3de2b333e18b18527b37604b2fe2f3,0x22c1950dc36511f4850d400d3b42dd0e43e535406d0fc1154dc20827c24d4441603244c50df1921b7359298041488419,0x2882d14680f121f1e126007919817812c08d2174293c023132841107338d45c23529435d48c2ad3e40a04700e90d01d4,0x36428d0bc40d0343154243c52cc32523400c3f40903701594002911f33b10100d13f84a91482f94404610af2611e04b1,0x42c30d24c3a516b2952c43cd41c1d52f42654d416c43804c0b41bd1530913b02414502e92703811d81ac2d83b915732d,0x2e630b3860fe41207219f2e530c03d03c1082f808c4842b533c0853bc2d531c23d0670994300542bc33540410c0843bd,0x15426d3841454ac33d2b405c4283c12d02892401c020130f42a47705236f01512f0b545b19622b4662d312d3e320e063,0x4cc3d541427d2dc16513f4651db16e4d226738a3af24228701d46706218242201f4aa33f0451740cc2f52640e5474375,0xe02e11a31a636a01a3e64bb09e23b28e36332e1e21df2213382b914745d1941f008122321e16643e25339e39b175044,0x4c612b3162db0e635b33640315649b0be40b1992eb44e07b1c534b13946b37e0433fe15b1490703903a92481012c0479,0x1631ad0640bd40c0781f931716d0772d231f23a28f4023372220b715a17f2c232f22a29f49a34f2a20e23a21274320de,0x1a503f48a2af3423f73f209227e37331e4cb1c63933a61fe4e602a0f74ad4b428536c0d52ec30525427514c1c447c0dd,0xad35349610e08244715d3b304d0942103e12b01912302993581b80b90684a84b905708a2fa21626e3831464130fd06c,0x41e0f21b220f48204729207e3821d71720ff24a1770191501214832b605a0a623332611b1be4d33ce0324de25b1292d7,0x3144d511c22d2143dd4c400543c2fd39445523c10d4e447d1c314d37c0c52fc43d1674d93c822933036109f0424ce31b,0x2d64631dd0073ba37f3122df45a38f0710381814bf3e235702d2e30663db1c91104944cd12443516f0754541053c4425,0x1070b234e2a33ee3fb0892fb2f610a0861eb40633335e02621a0bf12535f33240719d4a34be09b2ae0d60ba3072521ae,0x4982a12280e81584013e82a93480f91184414600b02d41f549c29d1a43b50cf17121342d01425d1e41a02e406527437d,0x3ac1642200511ef1d23d22bf47a4e730243720917b15e49307d0a435c1fd24444d0c32c147817920b3991304c13e0409,0x4ca04625e43320d2770d202e03620a30617e0933f11b348d0833014e81fc3a824905b13528c4051ec36d3cc2c532c095,0x2584390083411cf1f23b238746243f3aa2e727214f4a206e3922ff2f239f20527f14202739a44f1552ab3461ca2ba08f,0x10601b4263c322e29b1e93bb19e1e629e3f311d1230210a32a61de00643b2564e307626338e30343604e4c249f1a11a8,0x9a0aa26638b13e2830c637b14e2730314df07a2cf1b548b4163232362934a63431cd3d73621222de3134d63cb18e33b,0x534bd09c0f421c0883fc0cd1444153d421d2ac3451cb47500f1aa3fa4a702241f3ca4d72620ae3d61ce47242f30a0f6,0x124b728240f3da2b705924b4460ca17612e1431614900c93782791871890303914582390d73ad1f718d02c2451042bd,0x1112ef26a4273c203e0c20ce3b604a1c71fa11644345e0fb21502b49e4c327641b0692a73ea12611a3272ca3c74da25f,0x1e53bf37a46f1d10133ae1f644a24710245719a22746a05f1311403d04d13181f818c18438c2181a936728a4af33a3ff,0x2a81dc0c83790870090bb2c908044903b3494a00291e82593000c11e308e3f64ab4b63eb1b92cb46e18323e03340e32b,0x582814103d91371a22e20a20ee0cb48e20335617321102f0024c70491702901f444c39d0e705d46c2cd1330110982b1,0x1511200c44951ab2553044e507405043420c4d84893600e12e03113801d94183d11d346d22401c0350ac3d81382c8471,0x1bf2024e225743a16a2961ee32241727a37731a4cf1c204f3721124920c714a2f71090db47e36b11926b2ee3a3396453,0x3944b2461fb2ce28b4ae4b32862430963ab01617a06a26f2ea3a71692972321172aa1da1e72193403f93f01b40f0351,0x2501343504992a00044804210ef3953a42003100b118f2714203c903734d3ec2a534c49d29c3f500b20603a2370d910b,0xf341d02405513b4690a709d4bc4a53441cc0d84812b83391901802043ed2a40a539c0254a410028417c1284313b84e9,0x30e4db1b619317d15c4483a10e331d37419c2e84513980ec0f82511af12a25a39713205e4b23ef34a34713d3d336611e,0x3a00604b01412802d90ab3551bb0b618a3cf41a4872b210f16248f35a1ff0da47f2123df40a4973523e74ba0ea2260b3,0x4d049107f2253344b513c1680a91971ed3b72da45f44224f0fa2c732a22f29a1ea15f4451144dd25c0ed3dc0a82682f1,0x173e94b81880b80484c83210281bc1c84c93203711133fd1a73690972ed26c3854640202f02693883094e01b10c0040,0x33be42b4762c31c123f452152]
private def chunk5Steps : List Nat := [
  0x43f28f10d389fff3062d2,0x16324058fff4d1001,0x1091397fff35039e012,0x121341d0fff46b479001,0x12ed017fff12000e,0x314130fff0f32c9,0x33d131169fff1600f2,0x23a16c024fff497225,0x14b4c7071117fff1b237e,0x16e164418fff1ab147495,0x1ad4f12c3fff43428c,0x48229c440fff003109,
  0x40d3992bd195fff09e0e8,0x26a1f842efff4811c140f,0x4991d5243fff13421a,0x2f23bc41efff19d,0x49948918dfff3e43de,0x49a0ac0fe29afff489,0x3333df167fff4000ee4a2,0x4a42a21b641efff003483,0x7b437349fff26c184,0x40a25a0061ccfff115353,0xf94d72d5fff286204418,0x2c246c1ee266fff0f9,
  0x41527b3510e3fff1c849a,0x2f634846cfff0172f1001,0x1311035fff17a3b6122,0x1723ea1c2fff0372c3001,0x14ad1a7fff3ae14c,0x45645414afff29f2ab001,0x14cbfff18a3b8402,0xf449e340fff0632a3,0x26129b319fff05c464130,0x1723ec1d2494fff25901d,0x1d165493fff3a8194,0x4c1e8264fff2b7169477,
  0x611691274fbfff1e64e84d0,0x10203c43afff4b11b5001,0x1461fff3b02c6,0x3e03a020afff49b,0x285047041fff3483a03e0,0x370118fff25d4e53ab,0x27d505271fff25c49e3c4,0x35447a4c4fff0df141,0x4d130d23dfff2784a04c0,0x30c36afff04131b09d,0x1e51ff1f7fff1ee0aa320,0x4ee238198fff4851c7,
  0x33f08d353fff5163b84ee,0x11c4423c8fff4d7323,0x33d3172edfff3d2346,0x3d2378fff31733d,0x459213159fff494,0xb601a0cefff0c1139,0x1e34a3fff3c4328452,0x37a0f60e6078fff24d401,0x2e72594a9fff28827e1a6,0x46847efff2cb271093,0x27d4b71e1fff40e01a1fe,0x3463582cefff0d3001,
  0x1147459fff3ee3f0,0x3c60a202cfff1d1197,0x3c51672c5fff4040ee3c6,0x408206178fff4f52ff,0xa90393f5fff0260062aa,0x47a474fff42b2413d3,0x3452affff4b430247a,0x3d64e644031efff2bd291,0x36f213135fff30e3ae456,0xa84b82acfff00f36f,0x23bfff0160e61e6,0x1162fc27afff28b,
  0x8700f191fff054184,0x26e1f2202fff28f3ad087,0x87149215fff11413226e,0xc62504cc0acfff0e5001,0x108139dfff47c49a052,0x22c3d8fff4ab1db,0x255019129fff26a0e022c,0x8628421efff035,0x3516f34bfff1ec1ca086,0x521c251cfff309083001,0x1125479fff0de1f0,0x2d60623e6fff091,
  0x1913232053bdfff012186356,0x5344d82a6164fff4a734f,0x32b215fff050036362,0xae172354408fff2ab001,0x11c7271fff06245045c,0x29cfff40f22f,0x3232cb4cffff21426829c,0x2484b82f8fff3fd3cf,0x521173309253fff0c049c248,0x4ce0ba126fff0ad04b1d9,0x2fdfff2ae504180,0x15611efff3e1051,
  0x51261183fff1ac3141a2,0x2d402637cfff0290a7,0x1d706dfff43600c310,0x1fe00c15c3dafff41b1b3,0x32b2c90012b5fff4da,0x2602d207c1e2fff1a1001,0x1209223fff3322de3c2,0x15425c222fff221,0x1ad34dfff4802be0e0,0xe04642fcfff31b1f91cf,0x4bf3212a1fff4864f2350,0x10c2b201a336fff2a549d,
  0x3f0db4952bffff2be,0x3904ce23efff4bb3cb1e9,0x399455fff27e0ce,0xce4cc1f2fff34d4bd,0x49d249375fff372070,0x55406a292fff26d1db32d,0x1974cdfff272496,0x2f03a2fff26d2b3197,0x1971ed4df4b5fff370490,0x37c164fff1cf4cd,0x3b700b4b9fff0703903ec,0x20c44e3a8fff125391,
  0x2412651f755bfff302264,0x3ba458376fff21d55b1cf,0x32f2a9149fff52047a,0x37e42445a0defff23d1ab,0x3550215072affff144394,0x861fa4bafff56310b441,0xbb0edfff5063041e2,0x22c3ae324136fff0bb,0xbb1813effff552,0x30e0b855cfff08f41d0bb,0xe524dfff46a1e2,0x3941963f8320fff0b1493001,
  0x13f9105fff1d2394,0x1ca00e1d6fff0ed3f7001,0x1291fff0343ec,0x4624b232227afff3eb,0x993ed4b91d9fff4de068,0x683c244cfff13f24344fffe09837c099098ffe,0x4754d1fff548192,0xf8214136280fff0230bd,0x10d06dfff1d4444,0x1d60361a6fff2552b3,0x1232cd37bfff09831a,0x4765283e8fff3a1001,
  0x138f1b5fff466204,0x19c4842e6fff4a92bf,0x1bb2b3179fff1ea390108,0x1fa0e435efff557001,0x123b047fff390,0x3740e8074fff0cd577,0x4c5397019fff20214c1d0,0x26e2fa28228cfff001,0x10c7fff44c3ba21c,0x29a57cfff145459001,0x11cd4a1fff130454,0x4b21b427efff08b1b1,
  0x2ed2b52f7487fff52e13e,0x33a17e2443a0fff2d51f7001,0x11e54b1fff1ee324,0x2b412a3eefff25d2a1,0x339425fff0304544bc,0x32402a302316fff03d29f001,0x11253db263fff09c,0x29e140528fff4254e7,0x5871fd579fff2ea552,0x336272184fff1d13ef,0x1fd34ffff16e3d8,0x5100a8434fff431001,
  0x1305079fff0723aa280,0x2d404c4d0fff51b4c1,0x3f535dfff0862d4,0x3ec094038fff141497,0x3df4db4edfff0e4,0xea2f2060560fff05b46d149,0xd9315fff0e03a8074,0x743e411afff0d9,0x51d05d3c7fff14e1c0074,0x664a4584fff4ef2af001,0x15771c5fff3be56a,0x44e0dc3dcfff30734d,
  0x4e92c3fff030,0x304cc03816cfff04f1af093,0x3df145fff202322030,0x300d8458fff59d,0x3f10f72b1fff37a3740ba,0xba1980dcfff2572bd227,0x50b4e72d1fff0cc5a0,0xce386368294fff4151a9,0x1a92111d5fff4060ce,0xce1bcfff501361,0x26f2fdfff0b60ba,0x2883ccfff1f5,
  0x37b4c15a5fff1b6030,0x304ecfff20f44b521,0x329599441fff594074,0x74554388512fff0d50fd,0x2272e9fff524,0x38e4dc316fff4ff42b,0x2373f9051fff5122be,0x29c22a080fff09944b,0x13b1e1fff352030,0x106fff0d7001,0x14251e5fff06c132424,0x163ba318fff4f50c1,
  0x3e1573237fff276374,0x30e1ba1e2fff4a53e1,0x2ab5a3517fff0ae5b230e,0x12e5243bcfff339083,0x289315273fff06e506,0x50406afff363183571,0x2793fffff2c61f23d2,0x3e84a4340fff279,0x55540b565fff0fe16c19e,0x4e65bc47a0c4fff393277,0x25158938dfff57c09e5ae,0xae3a6360fff299251,
  0x1350eb2cbfff17248e4ba,0x1e85403e8fff317429,0xf55ab0c5fff31002c,0x2c4cafff56d411449,0x1071f512dfff43a428,0x1dc4bafff2833a34ef,0x467fff272126128,0x394026186fff1a1,0x414b9269fff12a1b4,0x2c452a206fff259329,0x45919d0fbfff1e820c3c8,0x186544fff4854d9001,
  0x140904748dfff37c,0x5be33cfff0b53d9509,0x19725bfff1261744c8,0x4ca0ea574fff16318d001,0x125d27bfff5be0d25c0,0x58c09cfff1533f5001,0x122b4b1fff49a334,0x5000363a0fff2793c3,0x11f12b2591e1fff5824743e6,0x5644103f2fff47137d,0x24f37549902dfff5d015c,0x4041b614cfff31f0bb001,
  0x159f481fff2505b8,0x4741ee13a1d6fff1570f7121,0x1090e9fff2162bc,0x885d8340fff1e53d3001,0x15333c9fff1a61a8,0x1e2594126156fff5a12e5,0x4494653d9245fff4e61e2,0x326462260fff339001,0x1515fff166106,0x4b850efff3b355f,0x2335ad3f5393fff55408654e,0x47631658afff3e1077563,
  0x5650772effff1ba2e2,0x2d0038fff10b49755d001,0x118119ffff1f60e42a0,0x3fe0f6002fff0b7001,0x154f533fff3fa060,0x2c41ca4f2fff4dd04d001,0x14874bbfff0ac01a2c4,0x9c0ce060fff453139,0x2613b30f7377fff,0x5b048c030fff299049,0xdb26d069fff2f221a,0x218214340468fff001,
  0x14b933bfff1e4174
]

private def cp6N : Nat := 1522
private def cp6Path : List Nat := [0x3a816813c55534c49d29c3f500b5990f80ec22401c3e42ad06301658e49b15653b2553044e50745cc16d3171f9078001,0x51844903b3494a00703903a92481010b84a14c032957807919817812c08d21722a29f49a34f5b10e03e94b81d92f04f9,0x4013e85dc1b448c35d2942355b40dd16358102346132f2c247726d38414527c24d44416058410d4e447d1c32c1478179,0x5690d73ad1f74ed24c3a509c5a41950dc36553c1a85e80a92db03515b3fe56318118f2714732c613a1d65ba3a72ea4ff,0x2201645805792702e95b82313c04290180611df22156f33245e4431161fa4ea2a659e36253f1a51342504e93b8431128,0x170923f23f734255f04533f4aa01f4221820ef0a12a80685d826c2ed0972795cb1c507b3851d45100945ac1382c8471,0x50245f2da3b75aa23f4fa52f16248f35a1ff0da47f2123df40a4973523e74ba0ea2260b330e1bb0b65db1091082f82f9,0x1591184414600f93482a92fb1893870fd09351157f26a2ef1113ff33a4af28a3671a92572722e73aa43f5225072e20a2,0x44c34421505c5481f11d038921b0f559c0555040ed3dc0a82682f13a05014c349e1a25974920c714a2f754d0f3291400,0x4300545505a941b06905b13528c4051ec36d3cc2c532c0953ac38d45c2884b11e006004919b0d64833c10c357d1bc39d,0x1d33d14183785883191b04e130807c40833157017409d20727d2dc16513f20a5df3214c80911531bd0b40100d1370531,0x33b5091880e90a74694f82413b04f14700a05a03014e81fc5942b03e12101000903f400c2343252cc3c54243150345bd,0xdf2a53ec34d5540505f03d441554c0f44fd52c5cd0734114903592980414884192784c13e04094982a12280e839c5c5,0x4d5574d216e1db4654fc23d3b42dd0333164235a13004392585913102003a439550c22d19445d1472b93380115e00b1,0x14638351e0d336e47b2be5e32610af4f51ef0515ef5e21ae25230707d49315e5330715cf52a02f21117335654b5ae043,0x39b39e2531311403d04d13181f818c18438c5152d42d02892401c05d04592380d81cc1440cd5731c64cb31e37327e413,0xf609a00f3f11b348d0835213803115902591e85513504992a05495b03b11f359d19c2e84513983f84a91485f130f175,0x4b728240f3da2b718a3cf41a4872b210f2010a30214632d62830c637b0090875b928b2ce0422620ae3d61ce47242f30a,0x13b30617e4263c322e29b1e90bb58515f0850bf2515982ac21d51c2cd46c05d18755d4045c02e11a35414203c9277572,0x57a0772d231f4ca26f06a5870b91b83582992301915000a435c1fd24444d5142255c42803244c527457511c1f44f0249,0x4533963a34fe52b4363032ee26b5d932711a2a73ea12651a17724a0ff1721d738207e2925b22370d95673fa297232117,0x5a61931b615a58a49f4c204e5f20f241e1860eb3de2b325d2fc43d1674d93c82293303615404214800040c05d1273031,0x6e3922ff2f239f1ba5d62cb46e1d23d22bf47a4e707219f2e502b1e619e3bb42e09b00e06b5d545450d22c11d3f329e,0x35512f01536f5320275ca2d74625c739a44f1552ab09e3e64bb56e1235c10d03711133fd1a75e94401b135f54214f4a2,0x4b44ad0f702a4e65431a12e350600a37a3bf5a24ee3b323e1c24cf31a37727a4173221ee29616a43a52711936b47e5ab,0x29a22f32a2c70fa24f4425e72021bf3510f015012106f5351af5e11585391ab4952a454514c2752543052ec0d536c285,0x3942fd43c0054c43dd2145250cc2f52640e54bf3e212e2564e315d4470825be17b20943730259f48a2af1512333261ea,0x56c03810c5340254a406c53836905821913039950833c56528408c48430c03d17c5682814103d91375ad47c1c423c455,0x53a0b75da0664f301d4670625de20b13e55340e32b1e537431d0e33a144815c1ed1971b220f4d53144253c410506458d,0x3ce4d31be4820471225c233e18b18505f46a22719a4f714923b28e36353e01b5892bb01e58631b0a605a13655b0961aa,0x4a53fc5c81c84c95600444cc3d54141903392b84815a83b915732d36428d0bc40d1033c61de2eb26e03610e13205e593,0x53610a2f60cb5262c30861eb40633330d42c3bd0845bc46d43420c4d84893600e12e04b04501f03200295301105d44bc,0x20d5834a629355618e3cb4d631324644b03956b4be4a319d1e708a5b60db1c904825c4dd1144452f449c1f559b48e203,0x1e15580995a729d1a43b54ec4751cb51957702d0133ed5d701a36a1a60fe38630b2e63ab43e04655e34334e0b225e433,0x2de5c317651b0895b703a2064de03245250f5ea05654e4db4865a33be42b4760530f121f2aa1da50a3972fa4ef3b25af,0x60035ee0522872423af0125921fe3a639317d4273c21e232e0d202e4560ba5374f246f1d15bf08140333635b0e650b,0x5e400d0d448511f0c537c14d54441d02404010424502c52d0c41205202c93284682d12d34bd5d30be40b2d90ab5e65eb,0x38f5125171cd3d75ed2b433d4ac4b55740303914582391c751d03c08821c0bd40c4f40b01c152337e41254f14227f205,0x4d049107f3811d85613403f93f05710cf0c11e34ae1432bd33456d0371ad58c0652e41a01e41dd0073ba37f3122df45a,0xe418d0574b94a83410802901705c927b37604b50e1830ee50313d34734a3ef4b244e1f21cf17a56a58f25a12a0e7559,0x980ac3d80281412084dc1150fc06d3543e557c07516f4351244cd4945954fb52e07657b16943b2fe25b1295bb34555c,0x54a4df07a2cf5d211237204f22233740228f23a45710224744a1f659a42a09f50552437d1075dd4b32862434f62f32b1,0x19645b0b558b01946b13934b3460fb59614e23632341648b1b524b4460ca2ba08f5624c700208e3f64ab4b63eb1b9357,0x5824a702241f3ca4d75521921b73a21274320de51338e2630ad3534961fb35e02657e16621e22351638b2660aa46622b,0x1442d2131711332164ce3d336611e5c61ca17f12531c2d53bc5a504c4385292c04794282180593682d81ac12d3e320e,0x40755a04a3b60ce3fb3ee2a35465b33ae11b0c95283790c81dc46402019926738a57621a51f2ca3c74da25f5e52bc335,0x14b2b55ec0a516c4d426503f0e22a25474e22ae15206753d1543754745b508b24e4eb10610b2b63db4c612b56603e0c2,0x81612602693883094e02041805641d541c3cd2c429516b5ce276]
private def chunk6Steps : List Nat := [
  0x1742dcfff4334f5001,0x13b9fff4e0,0x1284b250a3defff2df,0x56b321fff5561f4,0x5b21b022cfff3a130b,0x28f599fff2c8582,0x16238e472fff55b0b5,0xa705105ffff362,0x21e0da5eefff1994cd02f,0x1f3051431fff0082cc220,0xc8154112fff27d051,0x5140557bfff55a524,
  0x51a5fa3cc50efff2b936b0d5,0x46b3e3fff5d404e14c,0x78552504fff5d9001,0x10455cf41dfff3aa49c,0x4fa2a03b6fff26938d,0x5af52f273fff0b84fa,0x5d624c0c6fff00d561,0xaf3a321717ffff1dc2b4,0x2143bafff1594591df,0x52b28bfff11818a414,0x42e232042fff127587,0x5f53a75d1071fff42c04e,
  0x4e3d8fff0c1541,0x35300d119fff3245ea,0x5ec4d82d4fff015543,0x545015545fff34e422366,0x56658801c164fff53721754f,0x29f1b352dfff5d60a224c,0x1da32a066fff3dd,0x4753df231fff10c396,0x4e052efff4035cb475,0x41d58358dfff1742f84e0,0x226006098fff4a3001,0x1321415fff0ca608,
  0x2600a05c2fff0a948d193,0x1633d1367fff11613e538,0x2be52a1e00bafff0fb163,0x12337521bfff58c4301a4,0x821e4224fff4e1257001,0x12fb009fff5de1924d8,0x56512456fff50d291,0x28900741dfff33437a,0x50854a20afff2994b70e1,0xe1429fff4524fa,0x61a208fff0010215e1,0x5352e1013fff47e5d2,
  0x41e570fff47d3bf109,0x23b2f94c7fff1ac4c603c,0x3c3b6174fff0d5,0x1c707f61ffff1ba268,0x4be2d2144fff051219001,0x12cb3abfff13e534,0x3b25be4b2fff18347f,0x53143122bfff4844d4,0x49c460564fff1f32cb,0x45f3cdfff19813849c,0x1521383e0fff30d4a1,0x21321f1f7fff574,
  0x424340fff2c358d01d,0x1d2a140dfff5a84b2,0x5624a41f2122fff179,0x2471651a3fff5841ce192,0x1ba2fa0f4fff1af3ab,0x1dd1c5fff43c51631c,0x861de036fff2e55d3,0x51d0b5611fff1dc,0x1783bafff05162359b,0x5db5a7533fff01c41a,0x2cc41afff0af01b,0x1b4890b505dfff096618,
  0x158416632fff0cd2fb293,0x5033e5097fff27a,0x2280a82dcfff36347d,0x3b906f295fff3b0348,0x362292fff51d4db011,0x115fdfff164614,0x3dc1423ce60efff229,0x22b55529ffff10e5d43a6,0x3d8016078fff12d45f,0x2bb195301fff46228e114,0x1141aa124fff32f425,0x18532dfff24e236,
  0x1223cc5f4fff46100947b,0x2f94d5fff0265d02c2,0x612098622fff01d,0x1d0bd3d7fff1ec430370,0x516642fff3895875b9,0x1ed2b73fffff146314,0x3b4146242fff1991ed,0x5bd1df199217fff4961a6,0x1ec242fff3a951350d,0x32d0c1fff4565ec228,0x34052c57c148fff0c9105,0x5770ab3d5fff53e31a,
  0x28c522496fff3c701d,0x1d2470955edfff40038e,0x31e5481a0094fff4df0ff01d,0x1d421529fff606,0x62040219a078fff27d0db,0x3b32cb52dfff1bc24e,0x2460f4636fff2113b3,0x5ff259105fff2ea446,0x64c54a0eefff26919f,0x35d221fff57424031c,0x3262fcfff42349b01d,0x641001563fff53e,
  0xc04f42a8fff0550b5,0x1f10df4bffff35863819c,0x5c261c644fff315001,0x10852e3259fff35c5c2,0x510296186fff5ed4874bf,0x51707736dfff296510,0x60c3862b6fff44b001,0x13ab0a7fff09a248,0x4240c419e4a8fff2012bf001,0x148dfff2b4424,0x4963e8fff44948d001,0x1047501fff0463103fe,
  0x59801c4e4fff42b4315f3,0x5f549b64d243fff298020,0x27e47836e64cfff65325f001,0x126bfff2e2338,0x5b44ac338fff17f62350f,0x3071d91affff578662,0x25222e3a4fff5e14e9,0x1032015a1fff06c4b8,0x24421efff527001,0x105ffff34e6683f8,0x1a24c8fff3ff099,0x9926b29dfff3042ee,
  0x40456c114fff1bd289,0x1cf26f23ffff0400522ea,0x28c3b0152fff5c9,0x2015c12a5fff29c472,0x5d01f8fff26323d001,0x13a745bfff650296,0x64053c5e4fff2e3,0x12f0a95f1fff2de,0x5e650c28afff4594a7,0x67917b617fff4de140298,0x19a56a660fff2a3465,0x2f132512d0e1fff0e219a,
  0xa23ce1c0fff257483001,0x13cb07dfff3d066427e,0x36e2ca64a528fff66b001,0x14b9019fff1b632a,0x2cc05446c21afff58d3055d9,0xd750331ffff1382cc,0x240166458fff155615,0x47563108dfff508342,0x5ce4aa0d8fff5c705722f,0x18163d125fff25656e2c2,0x1263227efff5ef001,0x1359099fff,
  0x24a19e67cfff627549687,0x5954d3fff23e26c,0x41865c0e02bafff465,0x3e33613fd44dfff46c098,0x981d4496fff0bb183,0x36d0bf687fff17643c,0x1a6683cefff53b001,0x129940dfff45420c,0x2d250e18afff2ab1e7,0x29165d37ffff3fc214380,0xee0defff20f581001,0x12cd22b135fff5ba0ee,
  0x60c636206fff4311a7,0x4ed417537fff66e11a,0x5925540dcfff1a35b9,0x34f0095f3fff1ae,0x1aa57852cfff4ab4bd001,0x129f66ffff3641aa,0x53003a51afff477001,0x1197249fff51a,0x36040c16efff277683001,0x1567fff090532632,0x19053a5c0fff629567001,0x15935c33cbfff16405e,
  0x3b658e2c6fff3bd1212bd,0x4c716ffff1ac4a6,0x38e60e292408fff09b001,0x122b6993d7fff2880c6,0xc6182166fff5cf3df001,0x11cd1f5fff4ea17a0e6,0x312066380fff669547,0x38b64308b24dfff0ce312,0xa26962e4fff08728b35d,0x68164dfff6505cc,0x3b065e416fff0912ad,0x5d334ffff4be690,
  0x294290196fff66b00b,0xb1dd285fff50049244a,0x6a8492256fff0d54a1,0x51d38bfff53c,0x4b05744582f0fff541197,0x4135813abfff33230a108,0x30e0f646cfff0d550d,0x4db12d2a1fff5e442c,0x50a10835cfff3e14c14db,0x1a766b46ffff2f0302,0x3fe636064fff587047,0x473c7593fff246478,
  0x5c200e202fff3dd65355d,0x38b1b3fff5ea24c0ae,0xae424fff613,0x29d4574bffff36c5c4,0x4be254044fff2f75bb,0x37f0c94fffff6522be,0x2c003e154fff3a5543,0x2476bd145471fff5a6026028,0x57a5fe3f6fff25d3ab,0x53377245fff00a4fc57a,0x51801c1f8fff08554b,0x2537d115fff42057c1a2,
  0x37a3f8fff20116b,0x16b41548ffff632480,0x3203d0124fff2fb6a5001,0x1171fff62a,0x1f4144088fff02f3b1,0x31b137507fff3323142ba,0x6764882b0fff659,0x31126d6b9fff284676,0x67857c47afff22759b,0x59d5ef69bfff32e5440ee,0xee4aa2e0fff4df6c5,0x6235dd0c5fff1425a8,
  0x1aa554fff2d5203001,0x16b51e9fff528324,0x3060303a6fff57b03b,0x3114316d3fff39c354,0x65c48efff32f4b9,0x44b415fff41c3204e8,0x430586678fff47536f,0x3c363d219fff55e1c63b2,0x2e2412426fff48329f,0x66b46dfff0a26382ca,0x36416222e3bcfff4cb513,0x401571fff3d8310392,
  0x18c65efff0f75f3,0x67d33f463fff24c3d44d4,0x44017c6a002afff571295,0x62b5615f55b5fff2de,0x3463d023cfff6632ff001,0x1655fff196,0x59019a246fff4a7,0x2834b36c7119fff292,0x2c61a6fff22154b,0x47131f41ffff6b4366,0x33e23010c200fff21b001,0x129726125dfff196,
  0x2e662a21afff0ad157537,0x48d14bfff34038e266,0x67c0d45a8fff2d9001,0x15f5571fff0344642d4,0x35e2c8fff69320d,0x20d667fff48839c,0x4f622efff29d69b,0x60b457503fff35825e,0x40e3cc37efff0110e9001,0x108dfff5ec6b0010,0x100786b0fff09f001,0x10372effff370562,
  0x24e2ae644fff6ad001,0x15811ddfff1f2010,0x58576674fff31b049,0x492e746dfff3a82b0,0x2c407c1bcfff1af241,0x6f16b9fff3f21c2,0x1c25b0fff49d2ed,0x2815bb155fff680
]

private def cp7N : Nat := 1794
private def cp7Path : List Nat := [0x17f0f246701d4f30660de65b3690584b82816e04194880412983594904113280d86b818c1f83186ac08d12c60d483001,0x68400d1d71720ff6916204093e030433c62506c4a402541c22446d43420c6f409c06458d6440a05a03014e83b9287242,0x1556ef6aa13f20a5df3214c809147f21242e3bb6096a83812705795806516600843004395f06c15101302d02892401c0,0x53236f2d162f6820625de6d33bd6075ca4c612b5665fe19226e25b58e0166ce11b61e40b2d962768a2d74625c739a44f,0x2d6b75fa3060bb58515f05a1e65535a619317d3932fe43b6be0d26124176e25cf52a02f66249735260f4ea6e7219027,0x4660aa26638b69e04609b64914745d19422d50c3953a42000d92375b22923ae5b329140015958b64631b58664b519577,0x3a06892773c919041467c3482a92fb1894686fc1a51342506b01f11d038921b0f559c0556e455c34567f4e52ab19622b,0x1c662306e45b0b530c1bd1531512af48a59f30243720963b3261ea29a22f67255f04569f14a0c74925971a249e4c3501,0x5483b86d806163053410c2b514b64531c2d53bc5a504c6ed0a36413201f04504b02e040403d6035ce6e327e37331e4cb,0x2466d0cc2f526463d0a76e915b3fe56318100f6313f850865c24502c00543c2fd39445523c1c447c5ad0e465513b0a9,0x3f05710cf09a50a3972fa4ef3b25af70208e3f624a17751a1263ea2a71dd1e46bd36c0d52ec30525464d58416044424d,0x51d1c72396c70c95283790c81dc46402019926769961834903b29e0e635b3364030816634963530ad0746705613403f9,0x5292c04796eb6ae3e212e2564e36814782c11c347d4e410d44c1f411c57527414d37c0c567417539b6f55bc53d15403c,0x64c0ed3dc0a863c0041400796c03d04d15bf1d10133ed5d70ba45633a3ff11149315e5330710384d84893600e1658438,0x6a22bf3d21d246e68b5462a31e100334639e2531316085c927b68505f0c240755a04a3b60ce3fb1a936728a6170cd144,0x4e03093882692f00d10735cd52c4fd0f454c4153d421d3874bd6a72ba1ca5c611e3663d34ce2166ea04f47a4e70721ff,0x29412d3e36ad13c55534c49d29c3f500b5990f80ec5f824c4982a12280e839c5c533b5091886615701741d5564180204,0x1a75e90572b93381912302993582e86dc0b425c04869c53506f67548408c28456566c2353244c56340b02602f966807c,0xda65f4311285690d73ad1f74ed5a348667355e09351157f3221ee29660b3561732116332cd46c05d68754a4df61a0ca,0x68034421502b0062d368e0ab41e18627a37731a4cf1c223e4533966fa4d762233f4aa01f25230707d6673c242760208f,0x40f3da35f5a14233160331b13f369d0471225c233e68610a53620348e59b1f549c2f44451144dd61c6951af5e1158011,0x6ba12f3552eb6764ee5a23bf37a6af3e12101001a429d5a70996f73995674c22ce1b60ee55205269261f3a516b67e282,0x66a1da37f3ba0076dd16743d2fc6651df22156f33245e4431161fa0df6054f440c0bd21c4754ec3b56db10e62b1656df,0xc05d127368d5441a02e406558c1ad03756d3342bd1430a15505a941b2763ca41f0f121f2aa5f73cd6c36d61cb0192f7,0x62c5382585913104d93c81014f06e116362d5a41950dc36553c1a85e86c96d00696281683a84f9600361540421480679,0x32f2c263e2631de13205e5933ce4d31be4822b709201702953016136842821805906b5d545450d6c412561417c5152d4,0x1a15430fd6930a64fe52b6395982ac1d803944b24635e02657e16621e22351617b5be2e35066cb5e65eb4a53fc5c8461,0x5ee1fb4e94db54e0565ea50f6c21824226d75da0b753a69704d5574d216e1db2ee30343665a49f58a2064de03260e6a3,0x1b53e36328e23b24905b3e64bb56e1232dd3b423d4fc46569405055434d3ec2a52b45ed3d71cd51751238f45a2df312,0xc41205202c96985391ab4952a454514c2751cc61d0230fe1a636a01a67763a38a0fa24f4425e72021bf62a2d62830c6,0x60a3571b93eb2556ab44e07b1c542c66418518b1f931716d5cc6e51040403c02315b82e92bb5896481fc5942b00601e0,0x6521f21cf17a6164136e605347642b3be23366e4f619b01e6c650b2de5c317651b0895b703a6570e22a25474e202e036,0x2cc32523418d4b328667a6373f23f734218755d4cc3d546f4f253730d5f309e69b4c91c82384595d00c167811805103f,0x4637014d05590e712a66642a59a1f644a24710245723a28f4023376f21520bf5815783e96406711d35bd0343154243c5,0x4fb52e07649a5f643320d58357621a47726d3846a50eb3de2b325d22746a0ef5f56bc36d3cc2c504b3761e34ae6b618e,0x44624b1b548b41632323666b2f60cb5262c30861eb40633362e1bb30e0b322646b13934b3ee0123af6151244cd494595,0x5e00b113317121342d0143352bc5e56cc11d22c1d438563f5921fe3a66830b653b15649b34e20b13e5fb09655b1366b3,0x20f1b21971ed6b43754745b508b6592483a93900704a04600f917856c2d81ac1642204712c81385ac0946504a91485f1,0x60413528c4051ec0544305313706b90806113b328d5034c15683392b84815a862968805c5e420527f1053c44253144d5,0x18f1ba5d62cb69604e5f26bf07a2cf5d211237219e6a60ea4ba3e71290906540e529f22a2174290183e85dc1b448c35d,0x445600e05b134f0352db4b54ac33d6ec0a454d6f30f630a42f4721ce2b610b1064eb24e6b24b23ef34a34713d5fc6b5,0x4b664325e0b26de6bb07e6134e602a35a48f16252f4fa5ff13a2c60be5d338e5134b128845c38d3ac09532c6fd5b40dd,0x3504992a05495b03b11f359d19c07530f4da07f4912ff39263200e50245f2da3b75aa23f1c152337e41254f14264e4ab,0x5960fb6ee0a22e250752243f3aa2e727225764a3df40a19a4f714927825144052108348d1b33f111f5724b7449518179,0x56266f0224a758220e63615a32a2c769a1aa44715d68c1b80b958706a26f4ca31f2d207745219f2e561b40e38264214e,0x886b13134d63cb5f95006d16c81211502f12686f96a00f03512ef26a11a3275d926b1d65ba3a72ea4ff40168f0024c7,0x43e2a659e36253f3c10c36cd50439d1bc57d57c3e535406d0fc1154dc4850d419d4a34be56b6d516f4355f42ad3e451c,0x6d22f239f6f109f2714733d14183785883191b04e130820827c1456a452d1b73a21276692f81081095db38630b2e63ab,0x4c43dd2145253db4696906213a320110f2b248741a3cf18a6065cb2790972ed26c5d80682a83986f83314081e929b22e,0x2436013c342617e5bb6f60f33916ff3fa08a1e765d5740300100211982293304b94a84586383294c04a10b800c3f4635,0x15c4483a10e331d3741e532b6fe54214f4a24bf00a6da16a6265ab47e36b11952743a5ef5e21ae0635414206d94f8241,0x5d41101c967b5562934a665303e6fb5b60db65e43225f6a11a32e15c00310786194103d91371d96105c10d03711133fd,0x65657b16929723211757a4af45157332e1e20f74ad4b428528b50552437d1075dd6d46c55ec0a516c4d426538c1844bc,0x36432d1570e97002c42951ef4f50af2615e32be47b36e0d351e38314654b5ae04344164f0420822222620ae3d618350e,0x2441fd35c0283d80ac0982b12f35511e82595903113806a96f00491702903b04f14705b908700937b08551f2ca3c75fd,0x6e855860c41d06767d0bc40d1033c66ca6cf01501c6242dc27d20709d64725a58f56a0d62ae3431412805c422551444d,0x8341]
private def chunk7Steps : List Nat := [
  0x58049a218fff30f129001,0x1493323fff2b6414,0x282484672fff40d5bb,0x4e53d96c7fff2484bc,0x5946085a6fff4cf4d7,0x30b10139dfff4506a4594,0x1c5f869efff259001,0x10334f5fff07c2f601c,0x1c3a6fff01d1db001,0x1063353fff2422680d6,0x52e4c0006fff11b41b,0x2af295fff54c160322,
  0x824f4680fff07d4532af,0x2b55effff41258a6ca,0x21a386174fff3cd,0x27b0e1627fff6cc1b2,0x4c43a0688fff41f17d,0x17d195337fff68c294,0x27c60e42032afff6374af,0x5555effff1ec4da082,0x16664a150fff06d0b9,0x4bd5a3fff1c83ea,0x38662fff5c3001,0x1583547fff1c42ba19e,
  0x4d02a0fff62134d,0x36523f2791f1fff6683d0,0x1ac65240afff36700f,0xf6a1163fff028,0x1e44d250465efff4551cb,0x587033265fff23e1e4,0x70e1a0fff001,0x155b01165bfff28666a402,0x18e6e65a2fff25f55b001,0x14150adfff13e158414,0x2161602dcfff045471001,0x11cb20dfff5e6216,
  0x4483042843fefff1732fd,0x4904bfff02c21206e,0x63a508090fff17d,0x51f6756f9fff17e3825f0,0x50a594fff501335001,0x1093343fff1d82f86a8,0x6843f03ea22afff619001,0x123d5c5fff08e22213a,0x71468efff3130a1,0xa16e56d9fff43c714,0x3ec436458fff037657,0x6271b365f60ffff2b4106,
  0x106394fff3452fd627,0x1792e1fff008522342,0x536724fff62d093,0x35f321055fff,0x456666446046fff71954d,0x52501dfff3d0712538,0x1863f223c664fff4df,0x3790f929bfff2783f2186,0x40a656fff6097270d7,0x5c5515027fff360338,0x4ca0a45eefff005,0x51d9351fff2303d2,
  0x34e60606c2fcfff2bf001,0x15e167dfff58e476,0x56e19e298fff4fd15f,0x15f6791a3fff56e,0x598fff4dd46f72d,0xc72bb28dfff0a267e3e4,0x290566fff23b6b93a7,0x3016af559fff51259e35a,0x74454220afff021301,0x5a55c9fff0e66c602c,0x2c2f4524fff3fb541,0x5cd2cffff0c401c4b2,
  0x5520cc696fff0b92b3,0x3eb22bfff6bc108416,0x20c53c500fff6c50bd,0xbd6434c146dfff25055a,0x3de4a0202fff1ed609,0x58b73927dfff2c23de,0x52642e2a2fff58158d,0x2af6c7fff3666be,0x66c328096fff223451,0x13500d36dfff00847a5ce,0x3ae214fff337001,0x10a308ffff2706883ae,
  0x2565dc4b2364fff46712b001,0x112b469fff5964266a4,0x10e11e082fff17b06d,0x6d6e5317153fff4186a0,0x13248cfff55b5474ed,0x25714f08bfff282248,0x20e618650fff0b1549,0x4d76fb183fff5e2354,0x1282f4240fff3152b7073,0x7328bfff1922f4128,0x5ce730584fff06d001,0x1663fff19c3f66c8,
  0x1ce25a0a2fff2830bb001,0x141b4f7fff5163b21ce,0x4f63b259875afff50f5af,0x46d35f23b15ffff4483aa,0x34c4f00d0120fff20f4fd4b9,0x20571945ffff1a25e4,0x3ec1a238afff2872fb,0x3df509605fff2c075e,0x61a5c2272346fff53b44d,0x73d4613e9fff2d46cc,0x3725f2494fff3f143f,0x67d2fb6f72a3fff29c272,
  0x4ba48e6a0fff1d15dd,0x3cf143fff19a018410,0x42e6543ccfff2bf697,0x6995b7547fff250,0x25049e284fff2e52ff,0x3916bd6ddfff1a841c5b6,0xba17007cfff30554d,0x5ad2ed35f0b9fff5b64a2,0x6045da6befff4331a7001,0x1361fff33672c188,0x22201c630224fff2a3601,0x49f049fff28a5940c6,
  0xc645cfff57f04949f,0x1ef10b659fff466246,0x3e812e524fff543071,0x7139f3fbfff77060c,0x23e4ae424fff6c13fd,0x28363b17ffff7522721b6,0x4f04106fafff4c11b1,0x1b16754cbfff1f86181c2,0x1c456cfff4011b3,0x3cb557fff1ee4ac0ba,0x5e84146befff56506f,0x6f3056a7fff2ba,
  0x4a6118fff50542b1ad,0x42746bfff32c3d6286,0x52651a27afff5dd,0x7532dd247fff3c612e,0x6f8460fff4fd3c5001,0x1165fff70e106364,0x4840c0576fff767755,0x29f2b141dfff3bc43a,0x31000c66cfff4cb61b,0x14d1515e3fff042052594,0x4a607a4f4fff1556d3,0x3ed26f145fff3702e2170,
  0x770278fff5af319,0x5c70d3fff55407a4cc,0xc033e366fff02776148d,0x2755e15c1fff630008,0x809a726fff1b91a9643,0x2171ef233fff23659c6be,0x4f86b82e2fff12f247,0x59f2014b1fff71e4f8,0x5f253efff1956a1335,0x2f95cdfff72e20c,0x5de3802fcfff34f001,0x175f397fff5c4474,
  0x1d66641ecfff0f9001,0x15e30fffff5381385a0,0x6ec1843b0fff7434df,0x1bd55f195fff64a1846ec,0x5202aa264fff2770f970f,0x2dd3033a3fff168016520,0x1d40a6484fff46335f,0x48d4df49ffff67e,0x52c5c66f0fff2fb679,0x1c117bfff74e482116,0x11630a2823a6fff12d451,0x2210d11b31e1fff04a65e,
  0x128470fff239065221,0x2576b369ffff1c658a34e,0x27412266cfff78b28f,0x57d1fb363fff4b21ae,0x6420421e4fff6df59d545,0x70f3036a3fff79e6de422,0x5c633e3fefff567,0x371061663fff4925f22f8,0x78217a432fff3a96d5001,0x112b3e3fff0c2030,0x3de2e027afff349,0x24d4df1dbfff33e5a4,
  0x4941205e2686fff70724d,0x18739ffff12255c,0x50e7024c4fff3c1215,0x637725fff09476e336,0x2da46855e168fff32d1fb,0x51730d259fff4e2,0x12a59e686fff1e90ab,0xab28715dfff74e14c7b6,0x208772052fff317425,0x1611a13f3fff4723a4,0x49a44c40efff001,0x104f305391fff578078,
  0x2a70c2c2fff44378d,0x3451df079fff5422dc,0x4fe66e136fff77f2ff,0x6413c9637567fff450,0x1a64684dcfff3a50a9,0xa9401203fff3185003ac,0x25e39672cfff06f,0x67126f39bfff04425a380,0x4940382f8fff75b0f5,0x1cd3edfff26e110494,0x4406b64b6fff7a1047,0x48145901ffff4ec67e,
  0x1b25b029efff61f3e7437,0x499637fff1d878e2c2,0x10a64a082fff4bf759,0x103643469fff03a25410a,0x76a5e2fff2b1517001,0x14edfff70a5c4650,0x37a7861b061afff0e14fb,0x59f3bd3e9fff37a,0x3420460b2fff3052d1739,0x5e12d1fff1085a2,0x6682c4774fff2a9,0x4251c9663fff04e528,
  0x4080f6fff3af167001,0x171745dfff066346606,0x2d60a0178fff5cf089,0x892176abfff4082d6,0x1483b82a4fff1534d7,0x54513d785fff2ba29c,0x64c2e220042efff,0x7254ed6fdfff1460ae,0xae4d4602fff49d7a13af,0x67133d69bfff2b461c2e6,0x3fe31c338fff577089,0x1d51a5059fff,
  0x5a57e3e8fff6ab61f,0x4d507001fff040238,0x4f02a2210fff7192b1,0x40d3bd2f3fff68e,0x51c00e764fff13d5b940d,0x3752fb357fff34c25a310,0xd23c6510fff5bb0a1,0xa129772ffff15233c,0x6a83621de170fff0594e7465,0x3e30f3263fff2ca50c,0x4566dc6c4fff007347,0x62f6d157bfff6fc0fc0e4
]

private def templateData : List Nat := [
  0x849db896d8d69916512a74fab4b0e557fd52173b10ab70d17bf379d59180c04050bb54113064511cb2b876f19bb0fcf277981751f9363975f15a10207091014c531a30316c1359f01,
  0x3060ab73f14100907023d1583d91d6f0d9363c135c5310c51a94dd785711bb90eaf47b34312c9169f577e2dcd29d12577ad0811cb2b0fcf27792313a504050b975f9b5b179d591801,
  0x33d55a5b512a7b3131d0907028f95c5cf6397089d050b5f15046d258d0d17474b0e169f4d4511530a0f57a3498b99c1d31979d959731fdb7f1485679391c969102306375b710c1801,
  0x883692989d16131a3490f0ab7352711cb2114102306379d056b8f1b41b9db5775de651251a9b13bbf730b7d15040cd5020709632f2da7b3131d16c1d35f33a1030d17474b0e591801,
  0x3166512a74f0c51a90613c72f0dd32375af47dd8b6b0f577e2d0e0b975f15a155a504051410cd29d1257721070981d71f711b17028f67110849b10ab73f9561995d9d59189b5b9f01,
  0x849b10a0f577e2d85db896d0e0b05040c0dd32375af090747dd8b6bb93d15c333c72fa551a9061311cb2b0217801410cd2903166512a74fd583731db73f9561995d9d59189b5b9f01,
  0x833c7930a06370931a349b1a918bd751db7de8b616b8f0cb33923d783a1b9db573b9907671113a57f6d8d5f04050b2dcd65bf0d17020e1603a77d154b47101485d55d6fb512890f01,
  0x3a77d15831251d3879d4fd55d160e59cb07352704c39708bb0f25050bd75b9f8511530a2f2dcdc77855cfc595099b06a14b471014a349b1a9180c2b02170d29d11b41131d75de6501,
  0x849b10ab70dd381d785db896d8d699165120747b3431a0bb541b93d975f04051410094b0e0217802fcb2bcf277923751f710c9561995d9d59189b5b06451113c7150f57a303169f01,
  0x3169f577ea74fab4b0e0217802f0dd38213c715a155cf277923751f710c9561995d9d59189b5b060ab73f051410090712c92dcd29d1257721730b975f04a551a94dad0811cb2b0f01,
  0x3a74511cb21715b3725781b170d9391c97ad9816b27ad3fbb0f0a06879d050b7d15043b16c19953d161c36fb5a54710144dd7bd0eaf3d5509312b0207121f0833296963134f0c1801,
  0x8831251d35f151943038dcdc76bb9330b05399b06a14b47de8b0e028f5d1681da87652d2f0d177fdc89d16199530a0f57a349b1a9180c95091014856711134fd5bf7359079f04a501,
  0x30645b50c0dd323751f71b30bd785db896d0eaf09b93d15c333801461995d168231a3530a4dad081113c72fa504054312c92dcd2910ab0702179d59cb2b0fcf27791abb3bbf371801,
  0x849b145b50c951e094b0e16c135c5141c975f15a155cf27791a18bd399b5b9f57a353d1257721730b4fd58412c92dcd2910ab0702170dd323750a0603a705044193631311cb2b0f01,
  0x8111306a1036fb5372512c969910b0ed104a57f2b023f53a7b3395973b1a9187dde8b1f15c3978d0d5b17474bda87105509816b611405c1710c95573b1649dc632fcb2107350a0f01,
  0x36f8b1f15a14b47de6595099b0669632fcb2114c50a99071251410405c1710c2b023f53816b0f2578557f6d0e0b97c374593917bf0d29102376573b1649b1a9187d2da7b313110801,
  0x8490f57cd29d125772173b1458f67111306a10217802f0d530a995d9d59071220710c187e1563975f04a551d382d987dd8b6bb90eaf47b30b05439165bf37091014c531a303169f01,
  0x316c135c531c92da74fab4bd987dd8b6b0f570849db896d8d691009b90e0b0514a3530a06a10217802f0d0c187e1563975f04a551d3821311cb2ba94dd786d5841207bd399b5b9f01,
  0x30d93c778553d978d1db711cb21910b0e023f14c50a0f154bda879dbdd85f6d25375b1747de659557088312a77d6fb5a57f2ba9b13b99070910cd06134fd55d16498bcf05040c1801,
  0x8bb0f0ab7359f4dad160e59180c0dd3c12bcf8b61033d97c3740b7dde65bfd68312a74511cb21b31306699193c778557fa5b537256d8d1d950907023f14102376af15040539174701,
  0x3060a802fcb2b0fad0811a94d0dd38231c9160e02179d590747b343125d050441135fc514108d69911a9922730bb50cd58433c715a155cf27792375af09db896db73fbb3bbf371801,
  0x8490f8f67931c0a4dd78611a906030d17020e16c1357edd8b6bb93d15639720710c510b4fab0712a7050441135fc514108d699165951e6f2475af09db896db73fbb3bbf379d591801,
  0x81113060a7f14056b277ada87108d1d16033d975509312b6793c7788312c969910bd88525d65d9dbd0eaf15199907021747b3a7454d0dd35fc56db7a3490f573bbf9b5141040c1801,
  0x33dbd0e910bd88567930a7fdc63975509312b0207359fbb0fad3f14053917bf700db1a9180c046db7de8bcf1d16c172899b518312c9230669108d5fc576af1519434fab4113110801,
  0x8490f57cd29d12577094b0e020747b30bb50cd584a155a5041563975fc531a303064511131e6f0d530a4dd786357e2da70514102475dd8b6b8f67931c17bf3718bd39c112c9169f01,
  0x3060ab73f9561995d16651220710c510b4fab4b0e0207099b5b170dd38213a504c333c715a155cf2779d9889d59187e2da70514108d69bb0f8f67931c6d2677ad0811a94dd7869f01,
  0x30d0c0415c3740b2d2f836929d1899b06134f4319bb312bcf053959a1b933c7780910144d87d45b9f85d65d1681a3490f0ab735c576afab177fa5b512c908de8b0e02076711a91801,
  0x8bb9f4dd85f9b066929d27f141009dc63c12b31a381da6199530a0fad160e0217bf702313a5b512c97a19434fabaf15040cd683276bb9330b2d2f0d033dbd9d058921076711a91801,
  0x33f951e6f0d530a4dd78635c51410590709db8a3917023d975f9b2475dd8b6b8f67931c6d8d699165bf11a90613c7150fad08bb3b16c1122071b30bb50c187ea7050441b90eaf4701,
  0x8490f1563130645115bc92da705a303c51410590709db8a3917023d975f0441b90eaf478d69bb3b16c1122071b30bb50c951e6f0d53d1802fcb2bcf7edd8c992273b10ad988371801,
  0x8332910cdc7930a61c3d25939170d0c184511cb8f9509dc899b510bd885d6831207020eaf3d557f144dad3f5381da87d45b9fbb0f1504056b27355d16030613a547b3a77dde652d01,
  0x306138710cdc7930ab711089d4f43910bd885d6831207020e16c1998bd07dde65672b3181da61c3d259a14b478d975509dc899b51d45b9fbb0f15040514a349b1a9180c0d177fa501,
  0x849db8a3917bf11135f0441931c6db70dd38231c916c112a7051461033fbb0fcf7e2dcd291059cb2b020747b30b0eaf09b93d15639720710c51a9060a4dd786359f2879d988371801,
  0x33fbb0fcf7e2d0eaf47b30bb50cd58433c7150441b93dbd10090702179d2677ad08115b9f2879d98837c313060ab70dd38231c916c112a7051461992273b1458f67931c6d8ecd1801,
  0x33d55d0573b16498b0e02a9b11405a3b7110833c7781b6e5fc50a990767bd2f2da77dde65bf702376afab170d296910093181130637180c04150f8f5d9d4fd683128921740bb5a501,
  0x81113060a99533f05141009632f2da77dde65bf702376afab170d0c189b510b0e02a9b13b07121f72b339c12b67bdd8852578ad16038d1d95c52704150fd057ce553d97c3d27fa501,
  0x3166512a705044193630217bf11135f150fad08dd8c0eaf47b30b9720712273b10ad9883726771c6db73fbb3b0709b93d0645b50c951e6f0d2a101461995d9d59cb2bcf7e2dcd1801,
  0x8490f15c3330b05044193630217672ccf7e2dcd189b24750a4dd78626771c6db73fbb3bbf11130645b50c951e6f0d2a101461995d9d59a155094b0e2879ab07122071b34303166501,
  0x8bb6cb96a63131153d27f2ba9b13b16c1d48129330b5f9b06030d17020e593923d88567930ada6131a349dc890f15a14b47de8b99070910140504a5b5121f725bc99119434f0c1801,
  0x316c1d48129330b7d2d65125141b910099b06bf0d17020e5907359f4d458f0c0405141b6e5f15a14b47de8b1f722174879d4f43b768930ada6131a349dc890fd057081113c7ce1801,
  0x8490f57a3530a4dd78635c5312c020747dd8c0e0b4fd584125d9d591869911a6bb93d975f15631311cb170dd3822ad1802fa5040c51a90603a70514102475af09db8a9b5bc9169f01,
  0x38e1e6f0d9363c112a70514102475af09db8a9b5b0645b50c04411c6d0e0b4fd58433a155cf7e15c31311cb179d59186992c9169f287908490f57a3530a4dd78635c5312c02074701,
  0x3a77d154b899b06a183d85f043b1649dc63020e5939170d930a0fd057a3b76811134fab41b96a915bc97a08330b05144d45b512070910237685d65d35c527d48129d27f2b310c1801,
  0x81113a5474bda6199c172b339170d0c958f1b6e8d1dde8b1f930a0fd057a3b768bd0e910b97553d0637090712ca51d45b9f04058921144d4502c778ad1603a77d15c3748710ce1801,
  0x33fbb0fcf7e1563c112a7051410590747dd8c2071b30bd78635c5312c023d06131e6f24750ab70d1767110849b145b50c186992931c6d8e975f0441b90eaf09db8a399b5bc9169f01,
  0x849b14511cb17023d975f040c18692ad180db8a0f57a303c5312ccf7e1563c112a705141024751e6fb5411306bf379d590709b90eaf47dd8c2071b30bd786350ab70d9492c9169f01,
  0x811cc1747b3a7458f1b41b96abb6c277a19180c04154bda6131a3020e910b051485d65d9dbd6eb7350a2f0d0306a183d85f33291023b13b0712ca51d45b370963131d1649dc890f01,
  0x30613c84fd65d9dbd6eb7350a2f0dd45b3709079f04154b0e023f1d1649dc8921da87108d97c374b114050bb566121f3d55a57f2ba94391196c0f57ce180c95c5277aab1768110801,
  0x849b10a302e0e02a906a155a504050bd7869f57a353d1801461c313115b1767bd10cd189b2475af09db8a39c13528791a6b900c51d38231c916030d2aab0712a74fd58433c7150f01,
  0x3166596c5141c6db70d2aab0712a74fd58433c7150f57a32ccf7e2e30cb17bf11135f9b24751e6fb541b90eaf09db8a39c13528790849b10a0645023dbd10cd180c04050bd7869f01,
  0x3060a2f2d0e0b051410090735277aab410415a14bda61c374593923b1a9189b51d4811311213bbf0d17028fcc533f9557ce55d07da7b364c10cd68312ca16490f25781b6e8d970801,
  0x833c84f43196c0fad1666121f930a06038dce55a57fdc89d259392376de8b99070910abaf3d150405c1720c0d17020e0bd85fc6144d458fcc533f95573bbf2d8511131d70b5371801,
  0x306bf11a932c9160e0290cb179d26771c6db73fbb0f0a4dad08dd8ccf7e2ea7300d0c04a551d382135f9b2475af478ecd18bd1009b93d1563972071b30bd78635c51405c112079f01,
  0x849b145115b0603a74fd58412070290cb179d26771c6db73fbb0f0a995d05146132c9160e921a6b2879ab4bd98837c3131e6fb541040c0d94c715a15509105918692a340bd7869f01,
  0x8335f154b0e277a190bb5120702c84f43915b372578550931ca16033d1f722174b16214053923760a06131153d27f2ba9186abb6c0fad3f1d705d359f040c0d2910ab1768bd2fa501,
  0x33d550931ca160e5907125141930a06134fab17682bd057081153d27fdc899bbf0d0c043b99c1d48129330b2da77dde8b1f722174b1621410ce184502c815c44bda879d05a3490f01,
  0x8490f1563c11220710c51d382a303166596c514050441b90eaf47b30b98c313115b064590cb170207091059a12ad180db8a399b2475dd8ccf7e2ea7300d530a4dd786359f57cd1801,
  0x3166596c51405040cd5842879d9889d59a12a100907360a4dd7869f5708490f1563c112a7300d53d180db8a9b5b064502176711135f340b4fab4b0e55a551d382a32ccf7e2ecd1801,
  0x33d1f08337f2b020e277a196cb96a10090712a745112174b13b57a3b7350a0f15642f0dd45bca5141130637180c04c44bda879d4fd65d1649dc89d259cc17478d1d95c614050b2d01,
  0x83329ab176811a9b16299533f1dde8b0e91196cb96a10099b0613a5b566bf700d930a7f14050bd885d68312a7b3392376af60040c18bd6e2578ad5e16033d156402079fbb312b0f01,
  0x33f0504156330cb17bf11a906a155cf7e2e0e0207bd390849b10a0f909609db8a22730bb5411c6db70dd382135f342a1014619ac112a74f0cd5842879ab4bd988371869bb3b166501,
  0x849b145b5411c6d267709320cb30bd786d584a155cf7e1563988e1e6f0d530a06033f0504c313115b381869bb0f90cb179d5907020e929443125d36c514102475af47dd8c3b166501,
  0x81113c84f43196cb9330bd8859f0415c44b0e915b370907021747108d1d702376de8b99c2121f720c0d033d060a2fcc533f14053959186abb0f8f1b6e2578ad166695c64d45b5a501,
  0x33d9755d07da7b3640207099bc047108d1d702376de8b99c2121f720c186a910bd8859f0415c44b0e59cc533f140539170d930a06131108bb0f8f1b6e2578ad166695c64d45b5a501,
  0x8bb0fcf7e2ea730a504c3131e6fb50c2c32a3530a06030d1767bd1014619a49b145115bc9160e0207125d050b4fd584d7869f2879ab34c715a155099c4bd9889d26771c6d8ecd1801,
  0x30d530a9a490f5708dd8c3b1665bf11a9063818692a34c715c3131e6fb50c04419443921a6b903f96c5141059cb17023d2071b30b05c1120709b90ed180db8a2273b13a2475af4701,
  0x3169f04a5b566950907121f72217459180c0d930ab711a9b162c4134f4319bb6c0fad5e35277a089d051410ab5c17682b023f1d702376af1564978dce553d063725781b6e0e0b2d01,
  0x8de8b99530a2f0d0c18be451113603329101405c249b16203166695090712a77d1564023f1d702376afab5c06a1b96abb6c0f8fcc179d4fd683d8859f04a5b53725781b6e0e0b2d01,
  0x38e1e6f0d53a74fab4bd9889ebd101461c313060a4dd786d584a102176794920bb5411c6d2677ad369f28791a6b0f57cd189cbf110834c715040c9645903f05c1120709b90e166501,
  0x8115b06038e1e6f0d530a4dd786d584a155a5510b9847b343125d05a32ca9320c043c9a49db8ad1801461c313c7151a6b2879d9889ebd1009070217679492c9160eaf381869bb0f01,
  0x8de8b9907be10099b060ab7a3490f25781b6e0eafab17682bd07da7b33923761d70b5125e050b2d2f0db11462310cd683d885115cca16038d97553d156402a9186abb9f04c413a501,
  0x30dd481da879d05c212510b2d0eaf3d1564023f53d27f2ba9b1146231ca16490f58ce180cd683d88511cc17c0478d9708de8bd07da7b31360043b9907be1009b9dc899b060a2fa501,
  0x8bb0fcf7edd8c9a49b10a064590cb17bf11135f04053ac112207122730bb541b93d1563020e1665960907a04f0c0d53a7302ecd18bd101461033f1e6f2475af3826771c6d8e984701,
  0x3c5141059cb17bf1108bb0fcf7e2e300d53a7053ac11220710cb33c07099c4bd988d382a32c32c9160e553e9847dd8c9a49b10a064502c71504c313a5510bd78626771c6d8ecd1801,
  0x33d1f720c18be10ce55d07d2da7458fcc170207099b060ada879d4fab41040514a3b7115c9fbc0fad166695c64dd88525781b6e8d0d93c8154b0e0b97c4131d70b5125e35277a0801,
  0x89d4fd683a10316490f0a0637090735277ada87d4811360330bd88525781b6e8dce18be10ab41040c0d9391196cba0eaf15640217682b31a3b7115c9fbc43125e0514c64d45b56601,
  0x33e2071b30bd786115b382677094bd988d382a3530a30cb17020747dd8c0e55a52ecd18bd1014619a49b13ac112a70504c3130645b50c0d2ad1802c32c916a0bb0fcf7e1563980801,
  0x8dd8c0e5509db8ad1802c024096c514105918699241135f040c51a906bf1122730b4fd584a2031665125d0543b70d1767940a9a49b13a9c4bd988d3822a34c7151a6b0f573c074701,
  0x8de8b0e16c249dc899bc047b3642fcc53a758ce18451113060a0fd07d1504a55609105a3917023f051462033d97c44bda87d48129d27f2b310c0db13b9907121f7221740bb5662d01,
  0x33d9708de8b0e02c84fab5c370907121f7221740bb5a556d07d1504c44bda87d48129105a3917689391ca169f4d0d0c958f1b6e2578ad5e35c61405a354a758ce18451113060a0f01,
  0x849db8a2273b13a24750a063818691059cb17bf11a932c916a04fd5842879ab4b0e550907125d36c5141c6db740bb0fcf7ea7300d033e988e1e6fb50c2c02c715c313a504050b2e01,
  0x33e98c313a6b50c043c16652e300db10ad988d3822ad18014619ac1120702c7151a6b909645115b063818691059cb179e050bd786267709b90eaf47dd8c2071b343b740bb0fad0801,
  0x3166612079f040c0dd4811360150f8f95099b06c0474b0e563d978dce18be10141b6e2578ad5e35c64d4502176893c84fd683d8851108de8bd07d2da758a3540ada879d050bb5a501,
  0x8de8b99c212079f04050bb60c186a2933a1ba4193c84fd683d88511cc1702a9b162c4131d700d03a758a3540ada879dbe10141b6e2578ad16662d0eafab5c063709312bd07d150f01,
  0x38e9808dd8c207122730bb50c2ccf7e2e30a6553e060ad9889e05146132a453d180db8a0f573c9a49b145115b3818691059cb170dd382135f041563020eaf090747b343125d166501,
  0x89e05041563c112207122730bb50c2c020747b33c9a49db8ad180146132a453a857cd189cbf11a906a2b94294921a6b0f0a4d0d1767bd10094b0e2879d988d382135f342a03166501,
  0x833c84fab5c9fbc0fad3f140539c21207350a063709105a186a2903a745b60cd683277a196c8f95c64d0d54d27fdc8921740b2d2fa5563d1504c44bda87d4811311cc17020e166601,
  0x31666c047b43b990709105a186a2933c815a1ba411311cc17020e91930a063725781b6eb80db1a943125e9d051462312bd07dde8b1f7221740bb60c04c44bda87d481a3490f580801,
  0x8340b4f44b74096901c6d8e0dd382d9889e0514619a49db8a0f573c2273b145b50cd5842879ab07094b0e021767115b3818691059a2031665125dc71504c313060a30a655cf7e2e01,
  0x33e2071b33c22730b05a453d180db8a0f9096c514100907021767115b38c313060a302ea857cd18bd46b50c0dd382d9889e4dad3628791a6bb942041563c112c9160eaf478e980801,
  0x33d060a0f25781b6e8d97c4131d700d543fbc43196cba4193c8150405399bc01121741f72b43b99c212ca1649b11462312b020709102376afab1768be45b60c186a910b0e277a0801,
  0x8de8b0e02c8150f257809102376afab5c37186abc43196cba4104050bd88511cc179d4ead3f1462310c52d48129033d97c413060a2f0d54d27f2ba95a07359f50d683125e16662d01,
  0x306135f043c16652e300d2a34a251d382a453a8b30bd786d584125d360a4dad08bb0fcf7e15630207bd46900c96c514053a1767115b38267709b9421c6d0e2879ab4bd98810cd1801,
  0x849b10a9ac112207122730b4f44b740bb0f26771c6d0e92c9160306389e051461320c2caa5907021767115ba004c313a655094b48dd8ccf7e1563300d2a34a251d382d98810cd1801,
  0x8111306a103166612079fbc0fad5e35c6140504c44b0ed27fa556d07d1564978d1d70b60c186a91930a4e0d54a745023f958fcc179dbe102376de8b1f72b40bd8852578099bc04701,
  0x30d54a745023f958fcc179dbe102376de8bd07d1564978d1d70b60cd68312079fbc0fad5e35c6141b6e2578094c0e16662dce189bc047b40b0504c41306a1ba41930a4ed885110801,
  0x811cb17020e550907125d9e4d46b50c0d94c715a203a8b30bd786d58428791a6b9096c5141059186992c916a0bb0fad360a06bf488e98c3131e6f2475af3826771c6db7400504a601,
  0x3a8b30b98c3131e6f0d0cd584d786a0bb0fae1665125d0504a65509073628791a6b9096c514a4530a06bf48105918692ad180db8a9c4bd9889e4d46b53e1563302e0e021767110801,
  0x31666121f720c520bd8859f50439193c815196c277aab5c17681113609b060ada87d481a3b80d29105a186abc0f8f95094c0e563d97089d4e45020735c6141b6e2578ad5e0504a501,
  0x89d4e4511136033a1031666958f0c5241ba0eb0099b060ada87d481a3b80d29d27f1462994adc890f583bc047de8bd07d2da7b40bd885d683125e050415642fcc170207be10ce1801,
  0x3c514053a2475af09b942940a4dae16659690cb170d0cd584a251d382a453d180db8a22730b4f44125dc715043c9a07bd46020e28790811135f342a10ac5b06381869bb0fcf7e2e01,
  0x8dd8c0e0217672c32c9164ab10a9a07bd46111306381869bb0fcf7e2ea8b30bd78626771c6db7401e6fb53e98c34cd9889e05c11220710c0d2a03c5141009b94294c715043cbf4801,
  0x8bc43b80d9391196c277ada87d4811360330bb60cb43b1666c011cc179d4ed885d683a103060a994adc89d27f2ba95a07125e0504a5478dce189b4c0e560910146231a302c8150f01,
  0x31666c011084ab20a0637186abc43125e0504a5b63d1f7221740b97c4131d702376de8bd07d2d2fcc179dbe458f0cb43b990702c8150f25781b6e8d0d543f95c6141009ba0eb04801,
  0x8342ad1802c320c1869bb0fae401e6f0d53a8b33c1665bf484c0e55cf7edd8c9ac11220712273b10ad9881014610306382677090702aa59a2514294c71504c31311cb179e050b2e01,
  0x3c514108e980811cb1702c7154cd9889ebd464ed786d58428791a6bb90e0b05040c1869bb0fae4096901c6d2677090736a04f44125d16652e30a6b53e060ab70dd382135f9cbf4801,
  0x3a758ce189b061360043b07125e1666c011cc1702a9b20ada87105a390833a152411b6e8d1d700d543f051462994adc8921740b50d683277aac4c0e5609310c2b0fd07d15642f2d01,
  0x89dbe102376b037186abc4303c61405a3b80dd48129d27f2b021768115cca16c2120709ba4113600415642f2d0e0b9748b43b994adc892174b20a06a152aa310cd683277a196c0f01,
  0x38e98c31311cb17bf484cd988d382a4b70d0c040514619ac14ab2aa593a08dd8c207122730b4f44120702c715a2514294921a6bb90ed1802c32c916a0bb0f0a063826770910cd1801,
  0x8342a03c51405040c96901c6d2677ae5d360ad988d382a4b70db2aa590702c715c31306a2514294920bd786d58428791a6b0f573c166512a8b43a9cbf11cb17484c0e550910cd1801,
  0x8115cca16c2120748de8bd07d2d2fcc179dbe10094c0e56a5b63d1f7221740b0504156402aa0637186abc43038d97c4131d7023760a4e0d543f95c6141b6e2578ae359f500c2b0f01,
  0x30d543f95c6141b6e2578094c0e56a5b63d1f7221740b053917689391196c8f0cb444125e35277aac07be108d97c4131d7023760a4eae08115cca169f04156402aa0637186abc0f01,
  0x8dd8c9ac11220710c51aa1869bb44030d94920b988e1e6f24750a063826771c6db74014053a17671113c750ac5bc9164a0fcf7e15c34c0e553ebd100907029096c54ed786a004a601,
  0x3c54eae166596900cd584d78611cb179e0514a4530a06381869bb441a6b0f26771c6d8e0d94920b98c313c750ac5ba004154c0e02aa59a2b94252d382d988100907125d3628790801,
  0x33d1f720c524193c815196c8fcc179dbe102376de8b994adc89d27f146231ca169f04c4130646020709ba0eb048b444125e05a3b80dd48129330b2dce189bc0112174b20a0f580801,
  0x8330bd885115c37186abc0f0a4eae35277ada87105a3917682bd07d15642fa62da8500cd683a152d48129030d543f05c2120702aa061360043b166695c6141b6e257809ba0eb04801,
  0x3a8b46313060a30a6553e988e1e6f2475b05fc51410cd180cd584125d36a04e0d5340960907020e92c9164adb8ad1802c0f5708dd8ccf7e1504053a9c520bd78611aa59cb17bf4801,
  0x8112273b2aa59a2b9421c6d2677ae1603a8b413060a300d17672c0f573c9a5440960907020e921a6b2879ac5b389e05041563c11220710c1869101461c34cd988d3822a340bb66501,
  0x84a0f583bc011aa312bd07d1564020748de8b1f720cb444125e35c614a3b80dd48113603329d27fdc892174b20a2fcc179d0504a62dce18be102376b03709ba0e0bb63d0603166601,
  0x31666125e9dbe102376b037186a2933c815196cba0e02176893914204c4131d700d0cb444b840050bb63d06468f95c6141b6e2578090748de8b1f722174b20a994a0f583bc0110801,
  0x834a2b90eb0ac421c6d8e1e6fb6659609db8a9c060a300d0316a00415c313c7500cd5841207bd1014619ac14a0f57a4b8672c0217bf112273b2aa441a6b2879d9889e050b2ecd1801,
  0x316a004053a2475dd8ccf7ea857a402aa1869920b0eb05f15a2ba1059071220710cb463131e6fb6659609db8a9c060a300d17bf112273b214619ac14a0f90cb54d180a6488e980801,
  0x31666c0111360c614105a3923761d70b60c04050b50d683a1ba0eb048de8b99c212a82fcc170d540a4ed88525780931a42bd07d156497084a0f583b0702aa0637186a29d27fa62d01,
  0x833c815196cba3e1f72b444125e1666c0111360c614105a186a91421b6eb80d038d1d702376de8b994a0f58a42baa06379d05043b07021768930a4ed885257809310c520b0eb04801,
  0x33e150405c1120736a0bb0fae16659609db8a227320710c189c520b988e1e6f0db2aa593a24750a0613c75044b86794921a6b901c6d0e287908115b1702401461c34c4810cd56a601,
  0x8340bb6382677090736c54ed786a0bc32c9164a0fcf7e2e30cb17bf11aa180cd584a2030dd382d9889ebd1014a402901c6d0e2879540a0613c75044125d050415c34c488ecd56a601,
  0x8de8b0e028f9546115c37186a91196c0f583b0709105acc170d93c81504051462031666125e9d4eae350a0613603329d27fdc8921740bb642ba3e1f720cb444b8401d702376b04801,
  0x31666125e9d050415642f0d0cd683a256a6520bd885115c37c413060ab8401d702376b048b44491196c0f25781b6e8d9708de8b0e021768be101462994ab2468f950907a058ce1801,
  0x8342a031665125d9ebd4602c7150fae401410ac42940a9a0709db8a9c520b0504c34c0e2879d988d3821306a2ba69921a4450d584d786a0bc6b901c6db867115b170db261320c1801,
  0x316c14a0f156302aa180c96c54e0d940a9a0712c9520b0504c34c0ed1802ccf583c22735a3a17bf11cb5440141009db8a9c06a2ba69921a4450d5842879d988d38213a6488e980801,
  0x31666c011089dbe108d3e9748de8bd07da8500c52aa0637186a91421b6eb840bc3c07028f95c61405c2121f7221740b0e56094cda87d48113600415642fcc170db20a994adc890f01,
  0x89e5a0702c8150f25781b6eb840bc3cc011aa0637186a914204c4131d70b60cb444196c8f95c61405c2121f7221740b0e56094cda87108d3e9748de8b994ab20a2fcc170d03166601,
  0x316a0bc6b0fae5d9ebe6db8672c32c9524204050b2e300d1780db8a9cbf488ecd56091014c54e4602401e6f2475dd8c0eb03e060a9a0712a8b4135f34c7151a180cd584d786110801,
  0x811227320710c187e15630207360a0603166596901cba692a34a24c0e2879d9881014c54e46b63826770982a44a0fcf583cc06f0d179ebe6db86794920b05c112a8b4135f04a64801,
  0x84ab20a0f8f9546b60cd683d885a058a454d27fa62da82f0dd48113609b06c011cc179e25780907020e0b50ac4cda87105aa256d07dde8b99c212ca1603c61405041564978dce1801,
  0x31666125e35277a196cba3e06c011cc179e2578099c2376b048105a07020e0b50d683d885a058a454d27fa62da82f0dd4811360c61405041564978dce180c52aa312b0f0a4eae0801,
  0x8bc0f1563020709108e0d5c0638267756cf7edd8c0ed1802c320c043c16033ebe9e0514c54eae4054a84611cb1748b4131e6f2475b05f340bd786d584125d360a30a6b6652ecd1801,
  0x33e156302901c6d0e28791a0bd786d58412c95242ba69925c06382677ae4096c54e461108bc6b0f0a9a07091014053a2475b05f342aac170d945acb54a8b4131e6f5e16a0040c1801,
  0x31666c011aa4ed885d683a20207a058ce189c2376de8b99c212a850ac4c0e5609312bd07d156497084adc893a1768be108d1d70b60c0d93910b0504421b6eb8401462c413060a0f01,
  0x84adc893ac236277a196c0f0a0613601564978d1d70b60c958f1b6eb84014620316662d2f0d1768be10099c2376b048b40b0e020712a8050442ba3e1f722174b246115ca058ce1801,
  0x30d5c1767945a3a08dd8c0eb03e9856a648b463c2710c0405a4020709108e1e6f2475583c9a54d1802ccf7e15c313060a0fae166596c5144ed78611aa441220db8a9c520b2ecd1801,
  0x89ebed78611aab214619a54d1802c32c9164adb8a9c528428791a6b0f0a30cb17c0d55ec715c4985609108e1e6f2475583c0712a8b41306a2030d0c04a6484c0e0240050b2ecd1801,
  0x84ab246115c060a9a21740b97c4131d70b642ba3e1f720c958f1b6eb840bc0fd07d2d2fcc170d2903c61405041564020eb048b444125e9e25780907be10ce189c2376de8b3c166601,
  0x3166695c61405c212a850d683a202c81504c4340bd88536a0277ada879e5a074810ce180c0d29d27f2bd07d2d2fcc17c0382578094c0e56a652d48113064611084ab20ab840bc0f01,
  0x81113c750441252d382d9889e05141009070217484c0e5acb54d1802caab26132a44a0f267784d786a0bc6bba69920b988e6015a2031665c00d940a0638187edd8c9ac2710c04a601,
  0x3160eb0ac17020712a8b4131108dd8ccf583c9ac27122141c6db867be302ecd18464ed760c60a063809108e0dd35cc9520b7e156398563e20db8a0fae40053a24751e96900c04a601,
  0x3a805c21207488d3e981f72b40bd88536277a196cba0eb0099c23760a0f58ce18be101462310c04a652aa4eae08115c0613601564028f401d700d54d27fdc893a17689391ca16a001,
  0x84ab246b64213c815c434a2028f40bc0f0ada873825781b6eb80dd481320c04050bd885115c0603c61410094c0e56d07dde8b1f72b4441207488dce18be3a17689391ca16c236a001,
  0x3063826771c0a300dd35ca04ed7600405c22c02179e881009821311aa18692ad15acb54401486d584a2ba34c7154cd962320cb4a87e2e0e0bb6a648dd8c9a0712c9164a0fcf580801,
  0x8bcd9889e05a4b811aa18692aac42520b98c473b21410563e2071223cc06f0d940a802c021767be6d26b015040c5ec877ae1665120736c696099c0603a8b4131edd8c0e921a6b0f01,
  0x84adc893a9c2376b048de8bd07da8500cd6833429105a186abc3c0709ba0e91930a06031666125ec815a202aa4e0dd48132a454d27fa6520bd88536c6140504c413115c17682b0f01,
  0x30db20a0f58ce18be108d981f720cb444196c8fcc179e2578ae08de8b3c1666961d70b642ba0e91941b6eb84014629a21740b0504c413115c0646023e1564c21207099c2376b04801,
  0x8340b6015a24c48dd8c2071b4131122738810141c17c06f0db2aa441a6b0fae1665125242ba69bca0040c96c6750ab8672c020e9294c8770907365e9ebe6d2605a4822a0306381801,
  0x30dd35c17802c02aab214862605040c189c06a24c48dd8c2094c877ae160e921a44120736a0bc6bba692ad15a3ac271b41311cb54401e091024d760150f0ad96232ca08340bb6a601,
  0x340054491946413a6520b50d683125e1666961d700d54d27f1462c434a229105a0709ba0e277a196c0f15040c186abc3c9a2174b20a0646028fcc17c011084adc893a9c2376b04801,
  0x84adc893a17682b02aa060a4ed88536c6141b6eb80dd48132ca2ea805a40316c2121f720c04150fd07dde8b0e560907be108d3e98609c2376b048b40bb642946413115ca058ce1801,
  0x30dd3822aac17c02e66120736a0bc6b28791a44500cd584d78626771c6db867940a0613a6b638091024b214053a5aa2ba340b6004154cd96232a44a0f905e160e02c8cd1846110801,
  0x81154d1801410098213a6b63826053a5acc227320710cb4a8464e0d033e060a302e66120736a0bc6bba340b6004154cd988d35c17488ecd187edd8c6232a44adb64020e16c22c0f01,
  0x84adc89d27f30a652d48132ca16c212a805040c0db24611130603c614a4540ada879e5a186abc3cc038c434c8150f8fcc17020709108d3e1f72b40bd88536277aac4c0e56d07d2e01,
  0x3a805041564c212ca16a058ce180c96629a21740b50d683277aac07be3a23761d70b642941b6e2578094c0e92196cba3e98609c5c1702aa4e0d291014a4540a061311cc2c0fae0801,
  0x8dd6696096498c4735a071220db8ad1802c6894920bb6a6484cd9620316a00415a2ba69bc0fcf7ea8464eae4005c2710cb43a2413060a9a54822a101486118c0e02170dd35c381801,
  0x316a0bc0f0a0613889e500cd55e050b2ece8e9808dd6696096430cc901c6d2677ae405482d9629a071252420415842811221410acb03e56cf7ea8464ed7609cc06f0d17020e5a1801,
  0x3400514108d1d702376b0099c5ca0277a084adc89d27f30a652aa060a4e0d54a850ac07be3a17020e0bd885d68312ca16c236c6320c186abc0f90681113c81504c434a256d07d2e01,
  0x84adc89d27f30a652aa4e0d540a06a256d07d2e0e02179e5a180c96629a5e1666120748de8b1f72b44403400514108e6abc0f90681121740b9860041564131d702376b0099c5ca001,
  0x30dd3822a6a64c2715c1702aab2141056099c060a302e66120736c696901c42520bd76034a24c48dd8c20151a180c04053a24758668be6d0e16a0bc6b0f2677ae4054a8b413110801,
  0x811135086d5842836c60a30cc905ec8ce06038e1e6f0d1702aa44925c3809ba3480db8a0fd0053a2475b03ebe6d0e164ab21410ac42520bd760151abc32a4b8dd661207a0040c1801,
  0x84ab2469068115c179e25781b6e0e9266125e16a0277a196cba3ebe10094cda8738c4131d70b64294640207488e6abc0f15040514c632a454a850d683340bd885360a06030d0c1801,
  0x30d0cd683340b0514108e6abc3c16c212ca2e0ed27fdc899c2376b0090748b444b8409662c4131d70b64204150fae08115c060a9a2174b2469068946402179e5aa256d0287a191801,
  0x81154a84602905ec877ae16038e1e40053a9c061350d5846abca004150fd0c628791a180c0dd35c17484c0e5acc2207360ad98866960910563e98c473b2141c6d2612520b2e30a601,
  0x33e9808846abcd988662e0eb0ac1780144ed786682c0240053ac271b4a84611540a0638180c96091056d0c628791a9a07be300dd35ca004150f2612520b606e8e1e164adb6413a601,
  0x3400544b80dd481320cd683340b50ac070217c0111360c614108e6abc3c160e9266125ec81504a652aa4ed885360a06a256d0287a1918be3a9c2376b009dc89d27f30cc2c0fae0801,
  0x84ab246b6420405a403060a7f30cc2c0f15640217c0111360c614108e6abc3c160e0bd885367dde8c6cba3e981f720c961d700d54d22678094cda873818be3ac2120748b444926601,
  0x3066a920b0eb0ac42138810099c52d3826c0fae16c2715c170d2ad2c4732015a2ba3480db8a6430cc900cb4a87edd661207861108bca0048c9a540ad96232a402aab214053a5a1801,
  0x81113a6484cd96232826c900cb4a846024005144e0d2ad21c98563e1584d7609c52d4c2715c179e881009db8a6430cc220712ca791abca0048c9a540a0fae1603066a920b0e5a1801,
  0x84adc8a6eb8400544120709ba3e1564981f7221740b500c52aa06031666961d7023760a4e0d177f30a604c41311cc2c020eb048de8c6c0f587d2ece2a1014629a5e9e5a189c5ca001,
  0x30646b60c189c5c177f30a604c41311084adc8a6eb8400544120709ba0eb048b40bd885d68334c815a2029068be3ac236c614108e6a9219bc0fd0287a24760a4e0dd48132ca16a001,
  0x8bcd9626c0f266eb8360a060316a04e4611cc0702c8771c98c4730bb63809822a6a102413504412ca79ac42baa24c0e5a3a17c02e300dd4c20c2c32a44a8c207122140504151a1801,
  0x306a24c8a0f5808dd6612a8b41311aab23c0709db64300dd4881056a6488ece201504053ac2722214a40217c09c520bd76034806eb8360ad96232826c28ae160e5acc900c187e2e01,
  0x3401d9662c4340b051410094c0e56d0287ada8870b6421b170d540a4ed885d683a202906894641311aa06c0389e5a180c04150f58084adc8a6e8e6a92199a5e166612a850ac07a001,
  0x84adc8a6eb80dd42476de8c6cba3e1fb6421b0a4ed88672b40b9860c632ca16c2367d2e0eb0488e6abc0f15040c18be3a9c5c1702906894641311aa0603401d09101405441207a001,
  0x3c67586118c9a0768be3084a24c481056093282a40272b4130688d41a4412ca79540a0f15c4730b0e164adb8ad2043c580834802cd064c20c189cc02ece8e0d179e05144e46b6a601,
  0x8bcd962030d179e50acb03e150f266e8ece06131e40056c901c0a308412524204c498560932ca7954a84602720c189cc02e0e0b7e705ec877ae16a04e88101486118c9a0768bed801,
  0x84a0f58ce2aac07121f72b40bd886dc8a6eb80db24611cc2c023e9860c61410094c0e56d0287a24760a0613c815199a5e9e5a189c5c177f30a6040c52d48132ca2ea805a40316a001,
  0x31681320c520bd886dc8a6eb840050442941b0a4eae0811cc2caa0613c8150f58ce2aac0712ca2ea850d684da88700d17023e9860c61410094c0e56d0287a199a5e9e5a189c5ca001,
  0x8342a0316a0bc32a44a8cd0646a10ac17020e0b60c60a0f2677563e154cd988d41a9a07866811131e099c06c02e300db2141c425284d8be9e504412ca7954d20405c2720c2caa1801,
  0x33e154cda826c287954d204050b0e92ca6a2aac170d5c06380910568014a402720c18464eae16c2d4889e50441a9a0786a0bc322c681113c87784d8be30a6b6128a0f0a62c4980801,
  0x34096621405441207be3a17029068941b98600442ba3e060a9a5ec81584da88de8c6c0f58ce2a1009dc8a6eb80dd4811311084ab246b60cd622740b50ac4c0e9219189c5cca16a001,
  0x84ab20a7f30cc2c02179e5a0712a80514c632a454d2267884da88de8c6c0f58ce2a1009ba3e1564986004421311aa06030dd482d886720c520b50ac4c0e9219189c5cca16c236a001,
  0x3c60a300d0c18464eae4054a87e2e669658ce8e980811cc22b4131e76dd8c9a0712520b05141009db8ad21c17484c0e5a74203e56d06402725c06389e88d460150f905e16a004a601,
  0x8342a033e56780910ce662e300d5c0638180c2cd064c2d4889e50d60217484c0e5a7420b6128ad21c0a0f151a0b60040514c6965876dd8c9a07866811aa44b8a44ab23c168213a601,
  0x84ab246111306c0389e5a180cd684da88de8c6cba3e986004150f9068946402170d54a805c2360a7fa652d482d886dc8a6e0eb0091014c632a4038e6abc3c1666120748b40b7d2e01,
  0x340050b7d2e0eb009dc1c0a9a5ec830cc2c0f1584da1ede8c6cba3e986004a652d424d88672b44412ca16a058ce2a8a6eb80d170207481014c6320c18be3a9c5c061311aa4eae0801,
  0x89e8810ce8e1e40540a3064020e0bb638180c0d5ca004150f9096c6d005c2d41a9a8c20745acc2272b41311aa4492ca79ac1780144eae160306a24cdabc780907128ad2c49856a601,
  0x3060a30641350d68668bed88412a87e705e9e88662e0e0b056c900c0d5c174810ce8e1e76583c164ab2141c780907024096c66e6004150f26b03e9856a6b6381846118c9a547a0801,
  0x3400544921918be3a9c5ca058ce2ad22678094cda1e700d540a9a5e1666120748101486721c17020e0b500c9662c434c830847488de8c6cba3e061311cc2c0f1504a652aa4eae0801,
  0x84ab246b64204150f9068111306a256d0287a82d8209464c2360a80d622b40b98609c5ca058ce2a1014c6320c0d54d22678090712ca2ea805a403160e02179e5a187ed42476b04801
]

/-! ### Section 5: Verification Checkers, Base Table, Templates, and Strong Induction -/

private def checkAllSmallCycles : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (n, w) :: rest, exp =>
    match Nat.beq n exp && checkSmallCyclePacked n w with
    | true => checkAllSmallCycles rest (exp + 1)
    | false => false

private lemma checkAllSmallCycles_sound :
    ∀ (l : List (ℕ × ℕ)) (exp : ℕ),
      3 ≤ exp → checkAllSmallCycles l exp = true →
      ∀ n, exp ≤ n → n < exp + l.length → (sqGraph n).IsHamiltonian
  | [], _, _, _, _, h1, h2 => by simp at h2; omega
  | (m, w) :: rest, exp, hexp, h, n, h1, h2 => by
    simp only [checkAllSmallCycles] at h
    cases hc : (Nat.beq m exp && checkSmallCyclePacked m w) <;> rw [hc] at h <;> dsimp only at h
    · cases h
    rw [Bool.and_eq_true] at hc
    have hme : m = exp := Nat.eq_of_beq_eq_true hc.1
    subst hme
    by_cases hne : n = m
    · subst hne; exact checkSmallCyclePacked_sound hexp hc.2
    · exact checkAllSmallCycles_sound rest (m + 1) (by omega) h n (by omega) (by simp at h2; omega)

private def checkAllSmallPairs : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (n, w0, w1) :: rest, exp =>
    match Nat.beq n exp && checkMatchedPairPacked n w0 w1 with
    | true => checkAllSmallPairs rest (exp + 1)
    | false => false

private lemma checkAllSmallPairs_sound :
    ∀ (l : List (ℕ × ℕ × ℕ)) (exp : ℕ),
      checkAllSmallPairs l exp = true →
      ∀ n, exp ≤ n → n < exp + l.length → MatchedPair n
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | (m, w0, w1) :: rest, exp, h, n, h1, h2 => by
    simp only [checkAllSmallPairs] at h
    cases hc : (Nat.beq m exp && checkMatchedPairPacked m w0 w1) <;> rw [hc] at h <;> dsimp only at h
    · cases h
    rw [Bool.and_eq_true] at hc
    have hme : m = exp := Nat.eq_of_beq_eq_true hc.1
    subst hme
    by_cases hne : n = m
    · subst hne; exact checkMatchedPairPacked_sound hc.2
    · exact checkAllSmallPairs_sound rest (m + 1) h n (by omega) (by simp at h2; omega)

private def checkChunk (n : ℕ) (cpWords steps : List ℕ) : Bool :=
  let l := unpack12List cpWords
  match checkValidPath n 1 (endVal n) l with
  | false => false
  | true =>
    match Rope.ofListBalanced l with
    | none => false
    | some t => runChunk t n steps

private lemma checkChunk_sound {n : ℕ} {cpWords steps : List ℕ}
    (h : checkChunk n cpWords steps = true) :
    ∀ k, n ≤ k → k < n + steps.length → MatchedPair k := by
  simp only [checkChunk] at h
  cases hvp : checkValidPath n 1 (endVal n) (unpack12List cpWords) <;> rw [hvp] at h <;> dsimp only at h
  · cases h
  cases hro : Rope.ofListBalanced (unpack12List cpWords) <;> rw [hro] at h <;> dsimp only at h
  · cases h
  rename_i t
  obtain ⟨htw, htl⟩ := Rope.ofListBalanced_spec hro
  have hvp' : ValidPath n 1 (endVal n) t.toList := by
    rw [htl]; exact checkValidPath_sound hvp
  exact runChunk_sound steps t n htw hvp' h

private def checkTemplateList : List ℕ → ℕ → Bool
  | [], idx => Nat.beq idx 98
  | w0 :: w1 :: rest, idx =>
    let r := 24 + idx / 2
    let n0p := idx % 2
    match checkTemplatePair r n0p w0 w1 with
    | true => checkTemplateList rest (idx + 1)
    | false => false
  | [_], _ => false

private lemma checkTemplateList_sound :
    ∀ (l : List ℕ) (idx : ℕ),
      checkTemplateList l idx = true →
      ∀ j, idx ≤ j → j < 98 → ∃ w0 w1, checkTemplatePair (24 + j / 2) (j % 2) w0 w1 = true
  | [], idx, h, j, hj1, hj2 => by
    simp only [checkTemplateList] at h
    have := Nat.eq_of_beq_eq_true h; omega
  | [_], _, h, _, _, _ => by cases h
  | w0 :: w1 :: rest, idx, h, j, hj1, hj2 => by
    simp only [checkTemplateList] at h
    cases hc : checkTemplatePair (24 + idx / 2) (idx % 2) w0 w1 <;> rw [hc] at h <;> dsimp only at h
    · cases h
    by_cases hje : j = idx
    · subst hje; exact ⟨w0, w1, hc⟩
    · exact checkTemplateList_sound rest (idx + 1) h j (by omega) hj2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem smallCycles_ok : checkAllSmallCycles smallCycleData 32 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem smallPairs_ok : checkAllSmallPairs smallPairData 41 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk0_ok : checkChunk cp0N cp0Path chunk0Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk1_ok : checkChunk cp1N cp1Path chunk1Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk2_ok : checkChunk cp2N cp2Path chunk2Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk3_ok : checkChunk cp3N cp3Path chunk3Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk4_ok : checkChunk cp4N cp4Path chunk4Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk5_ok : checkChunk cp5N cp5Path chunk5Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk6_ok : checkChunk cp6N cp6Path chunk6Steps = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem chunk7_ok : checkChunk cp7N cp7Path chunk7Steps = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem templates_ok : checkTemplateList templateData 0 = true := by decide

set_option maxRecDepth 20000 in
private lemma matchedPair_base (n : ℕ) (h1 : 41 ≤ n) (h2 : n ≤ 2033) : MatchedPair n := by
  by_cases c0 : n ≤ 79
  · exact checkAllSmallPairs_sound smallPairData 41 smallPairs_ok n h1 (by change n < 41 + 39; omega)
  by_cases c1 : n ≤ 254
  · exact checkChunk_sound chunk0_ok n (by change 80 ≤ n; omega) (by change n < 80 + 175; omega)
  by_cases c2 : n ≤ 481
  · exact checkChunk_sound chunk1_ok n (by change 255 ≤ n; omega) (by change n < 255 + 227; omega)
  by_cases c3 : n ≤ 734
  · exact checkChunk_sound chunk2_ok n (by change 482 ≤ n; omega) (by change n < 482 + 253; omega)
  by_cases c4 : n ≤ 996
  · exact checkChunk_sound chunk3_ok n (by change 735 ≤ n; omega) (by change n < 735 + 262; omega)
  by_cases c5 : n ≤ 1256
  · exact checkChunk_sound chunk4_ok n (by change 997 ≤ n; omega) (by change n < 997 + 260; omega)
  by_cases c6 : n ≤ 1521
  · exact checkChunk_sound chunk5_ok n (by change 1257 ≤ n; omega) (by change n < 1257 + 265; omega)
  by_cases c7 : n ≤ 1793
  · exact checkChunk_sound chunk6_ok n (by change 1522 ≤ n; omega) (by change n < 1522 + 272; omega)
  · exact checkChunk_sound chunk7_ok n (by change 1794 ≤ n; omega) (by change n < 1794 + 240; omega)

private lemma matchedPair_all (n : ℕ) (hn : 41 ≤ n) : MatchedPair n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n ≤ 2033
    · exact matchedPair_base n hn hbase
    · let r0 := n % 49
      let r := if r0 < 24 then r0 + 49 else r0
      let n0 := (n - r) / 49
      have hr1 : 24 ≤ r := by dsimp [r, r0]; split_ifs <;> omega
      have hr2 : r ≤ 72 := by dsimp [r, r0]; split_ifs <;> omega
      have hdiv : 49 * n0 + r = n := by dsimp [n0, r, r0]; split_ifs <;> omega
      have hn0_ge : 41 ≤ n0 := by omega
      have hn0_lt : n0 < n := by omega
      have hmp0 : MatchedPair n0 := ih n0 hn0_lt hn0_ge
      let j := 2 * (r - 24) + n0 % 2
      have hj98 : j < 98 := by dsimp [j]; omega
      obtain ⟨w0, w1, hchk⟩ := checkTemplateList_sound templateData 0 templates_ok j (Nat.zero_le j) hj98
      have hjr : 24 + j / 2 = r := by dsimp [j]; omega
      have hjp : j % 2 = n0 % 2 := by dsimp [j]; omega
      rw [hjr, hjp] at hchk
      have hres := gerbicz_step hr1 hr2 hmp0 hchk
      rwa [hdiv] at hres

private lemma matchedPair_to_isHamiltonian {n : ℕ} (hn : 3 ≤ n) (h : MatchedPair n) :
    (sqGraph n).IsHamiltonian := by
  obtain ⟨P₀, _, hp0, _, _⟩ := h
  have hclose : IsSquare (endVal n + 1) := by
    simp only [endVal]
    cases Nat.beq (n % 2) 1
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  exact validPath_to_isHamiltonian hn hp0 hclose

theorem solve_mo_119062 : ∀ n : ℕ, 32 ≤ n → (sqGraph n).IsHamiltonian := by
  intro n hn
  by_cases h40 : n ≤ 40
  · exact checkAllSmallCycles_sound smallCycleData 32 (by omega) smallCycles_ok n hn
      (by change n < 32 + 9; omega)
  · exact matchedPair_to_isHamiltonian (by omega) (matchedPair_all n (by omega))

end MO119062

theorem OMA.solution : type_of% @OMA.S_mo_119062.main :=
  MO119062.solve_mo_119062
