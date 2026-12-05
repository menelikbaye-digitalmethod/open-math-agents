import OMAReductions.R_oeis_a006946_R2_H2_R1

-- Step oeis-a006946.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a006946.R2.H2.R1
-- Credit: @rich2600
-- Method: Binary Equation Paths (BEP, https://github.com/bepCreator/ndd), orbital view:
-- rotation orbits (necklaces) of binary words are odd cycles of the de Bruijn graph for odd n,
-- and complement symmetry closes the last +1. The +1 argument formalizes Lichiardopol,
-- Independence number of de Bruijn graphs, Discrete Math. 306 (2006) 1145-1160, Prop. 4.3(b).
-- No computation over the 2^n vertices: one counting theorem covers all eight orders.

/-! A006946 step R2.H2.R1.H1: Lichiardopol's upper bound for odd orders, via the BEP orbital
view (rotation orbits = necklaces, plus complement symmetry). Binary Equation Paths (BEP,
https://github.com/bepCreator/ndd). -/

namespace A006946H1

open OMA.S_oeis_a006946

variable {n : ℕ} [NeZero n]

/-- Cyclic left rotation of a binary word. -/
def rot (u : Fin n → Bool) : Fin n → Bool := fun i => u (i + 1)

lemma rot_iter (j : ℕ) (u : Fin n → Bool) (i : Fin n) :
    rot^[j] u i = u ⟨(i.val + j) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction j generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [rot]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', ← Nat.add_mod, Nat.add_assoc]

lemma rot_iter_n (u : Fin n → Bool) : rot^[n] u = u := by
  funext i; rw [rot_iter]; congr 1; apply Fin.ext
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma rot_injective : Function.Injective (rot : (Fin n → Bool) → (Fin n → Bool)) := by
  intro u v h
  funext i
  have := congrFun h (i - 1)
  simpa [rot] using this

lemma rot_bijective : Function.Bijective (rot : (Fin n → Bool) → (Fin n → Bool)) :=
  ⟨rot_injective, fun v => ⟨fun i => v (i - 1), by funext i; simp [rot]⟩⟩

lemma shifts_rot (u : Fin n → Bool) : shiftsTo u (rot u) := by
  intro i h
  simp only [rot]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt h]

lemma rot_iter_comm (j : ℕ) (u : Fin n → Bool) : rot (rot^[j] u) = rot^[j] (rot u) :=
  (Function.iterate_succ_apply' rot j u).symm.trans (Function.iterate_succ_apply rot j u)

/-- In an independent set, a word and its rotation are both present only for constants. -/
lemma no_two {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hu : u ∈ S) (hr : rot u ∈ S) : rot u = u := by
  by_contra h
  exact hS u hu (rot u) hr ⟨fun e => h e.symm, Or.inl (shifts_rot u)⟩

/-- Gaps: a word and its rotation both outside S. -/
def G (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun u => u ∉ S ∧ rot u ∉ S)

lemma card_preimage_bij {φ : (Fin n → Bool) → (Fin n → Bool)} (hφ : Function.Bijective φ)
    (A : Finset (Fin n → Bool)) : (Finset.univ.filter (fun u => φ u ∈ A)).card = A.card := by
  classical
  let e := Equiv.ofBijective φ hφ
  have : Finset.univ.filter (fun u => φ u ∈ A) = A.map e.symm.toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm]
    rfl
  rw [this, Finset.card_map]

/-- The gap identity: 2 |S| + |G| ≤ 2^n + (constants in S). -/
lemma gap_identity {S : Finset (Fin n → Bool)} (hS : isIndependent S) :
    2 * S.card + (G S).card ≤ 2 ^ n + (S.filter (fun u => rot u = u)).card := by
  classical
  set T := Finset.univ.filter (fun u => rot u ∈ S)
  have hT : T.card = S.card := card_preimage_bij rot_bijective S
  have hGc : G S = Finset.univ \ (S ∪ T) := by
    ext u; simp [G, T]
  have hU : (S ∪ T).card + (G S).card = 2 ^ n := by
    rw [hGc, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hI : S ∩ T ⊆ S.filter (fun u => rot u = u) := by
    intro u hu
    simp only [Finset.mem_inter, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨hu.1, no_two hS hu.1 hu.2⟩
  have h1 := Finset.card_union_add_card_inter S T
  have h2 := Finset.card_le_card hI
  omega

/-- Gap count along the orbit window of u. -/
def f (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : ℕ :=
  ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card

lemma sum_f (S : Finset (Fin n → Bool)) :
    ∑ u, f S u = n * (G S).card := by
  classical
  unfold f
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ j ∈ Finset.range n,
      (∑ u : Fin n → Bool, if rot^[j] u ∈ G S then 1 else 0) = (G S).card := by
    intro j _
    rw [← Finset.card_filter]
    exact card_preimage_bij (rot_bijective.iterate j) (G S)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma iter_ne {u : Fin n → Bool} (hnc : rot u ≠ u) (j : ℕ) :
    rot (rot^[j] u) ≠ rot^[j] u := by
  rw [rot_iter_comm]
  exact fun h => hnc ((rot_bijective.iterate j).1 h)

/-- Alternation: with no gap in a stretch, membership flips at each step. -/
lemma alt {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) (s t : ℕ) (hno : ∀ j, s ≤ j → j < s + t → rot^[j] u ∉ G S) :
    (rot^[s + t] u ∈ S ↔ (rot^[s] u ∈ S ↔ Even t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (fun j h1 h2 => hno j h1 (by omega))
    have hg := hno (s + t) (by omega) (by omega)
    set x := rot^[s + t] u
    have hx : rot^[s + (t + 1)] u = rot x := by
      rw [← add_assoc, Function.iterate_succ_apply']
    have hne := iter_ne hnc (s + t)
    have notboth : ¬ (x ∈ S ∧ rot x ∈ S) := fun h => hne (no_two hS h.1 h.2)
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [hx, Nat.even_add_one]
    constructor
    · intro h
      have : x ∉ S := fun hx' => notboth ⟨hx', h⟩
      tauto
    · intro h
      by_contra h'
      exact hg ⟨by tauto, h'⟩

/-- Every window of odd length p holds a gap when rot^p fixes u. -/
lemma window {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (s : ℕ) :
    ∃ j, s ≤ j ∧ j < s + p ∧ rot^[j] u ∈ G S := by
  by_contra hc
  push Not at hc
  have h := alt hS hnc s p (fun j h1 h2 => hc j h1 h2)
  rw [Function.iterate_add_apply, hp] at h
  tauto

/-- If rot^p fixes u (p odd, n = p q), the window [0, n) holds at least q gaps. -/
lemma f_ge {S : Finset (Fin n → Bool)} (hS : isIndependent S) {u : Fin n → Bool}
    (hnc : rot u ≠ u) {p q : ℕ} (hp : rot^[p] u = u) (hodd : ¬ Even p) (hn : n = p * q) :
    q ≤ f S u := by
  classical
  have hw := fun t => window hS hnc hp hodd (p * t)
  choose g hg1 hg2 hg3 using hw
  unfold f
  have : (Finset.range q).card ≤ ((Finset.range n).filter (fun j => rot^[j] u ∈ G S)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, hg3 t⟩
      have := hg2 t
      have : p * t + p ≤ p * q := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p ht
      omega
    · intro a _ b _ hab
      have ha1 := hg1 a; have ha2 := hg2 a; have hb1 := hg1 b; have hb2 := hg2 b
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : p * a + p ≤ p * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
      · have : p * b + p ≤ p * a := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p h
        omega
  simpa using this

/-! Part 2: the explicit words of Lichiardopol's chain (n = 2m+1, 1 ≤ s ≤ m, a = n - 2s):
V s = 0^a (01)^s, B s = 0^a (10)^s, A s = (01)^s 0^a, U s = (10)^s 0^a. -/

def Vw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 0)
def Bw (s : ℕ) : Fin n → Bool := fun i => decide (n - 2 * s ≤ i.val ∧ i.val % 2 = 1)
def Aw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 1)
def Uw (s : ℕ) : Fin n → Bool := fun i => decide (i.val < 2 * s ∧ i.val % 2 = 0)
def zw : Fin n → Bool := fun _ => false
def cw (u : Fin n → Bool) : Fin n → Bool := fun i => !u i

lemma modn {x : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

section chainwords
variable {m : ℕ} (hn : n = 2 * m + 1)
include hn

lemma rot_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) = Bw s := by
  funext i
  have hi := i.isLt
  have e := rot_iter 1 (Vw s : Fin n → Bool) i
  simp only [Function.iterate_one] at e
  rw [e]
  simp only [Vw, Bw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotA_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s] (Vw s : Fin n → Bool) = Aw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Aw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma rotU_V {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) :
    rot^[n - 2 * s + 1] (Vw s : Fin n → Bool) = Uw s := by
  funext i
  have hi := i.isLt
  rw [rot_iter]
  simp only [Vw, Uw, decide_eq_decide]
  rw [modn (by omega)]
  split_ifs <;> omega

lemma V_nonconst {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ m) : rot (Vw s : Fin n → Bool) ≠ Vw s := by
  rw [rot_V hn hs1 hs]
  intro h
  have := congrFun h ⟨n - 1, by omega⟩
  simp only [Vw, Bw] at this
  have h2 : (n - 1) % 2 = 0 := by omega
  simp [h2] at this
  omega

lemma adj_z_V1 : deBruijnAdj (zw : Fin n → Bool) (Vw 1) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [zw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [zw, Vw]
    symm
    simp only [decide_eq_false_iff_not]
    omega

lemma adj_U1_z : deBruijnAdj (Uw 1 : Fin n → Bool) zw := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [zw, Uw] at this
  · intro i h
    simp only [zw, Uw, decide_eq_false_iff_not]
    omega

lemma adj_U_A {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Uw s : Fin n → Bool) (Aw (s - 1)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Uw, Aw] at this
    omega
  · intro i h
    simp only [Uw, Aw, decide_eq_decide]
    omega

lemma adj_B_V {s : ℕ} (hs1 : 2 ≤ s) (hs : s ≤ m) :
    deBruijnAdj (Bw (s - 1) : Fin n → Bool) (Vw s) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨n - 1, by omega⟩
    simp only [Bw, Vw] at this
    have h2 : (n - 1) % 2 = 0 := by omega
    simp [h2] at this
    omega
  · intro i h
    simp only [Bw, Vw, decide_eq_decide]
    omega

lemma adj_A_cA : deBruijnAdj (Aw m : Fin n → Bool) (cw (Aw m)) := by
  refine ⟨fun h => ?_, Or.inl ?_⟩
  · have := congrFun h ⟨0, by omega⟩
    simp [Aw, cw] at this
  · intro i h
    simp only [Aw, cw]
    by_cases h1 : i % 2 = 0
    · have : i < 2 * m := by omega
      simp [h1, this]; omega
    · have : (i + 1) % 2 = 0 := by omega
      simp [this]
      constructor <;> omega

end chainwords

lemma mem_G_iter {S : Finset (Fin n → Bool)} (u : Fin n → Bool) (j : ℕ) :
    rot^[j] u ∈ G S ↔ rot^[j] u ∉ S ∧ rot^[j + 1] u ∉ S := by
  simp [G, Function.iterate_succ_apply']

/-- One chain step: with a single gap on the orbit of V s, the gap pattern forces A s, B s. -/
lemma step {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m s : ℕ} (hn : n = 2 * m + 1)
    (hs1 : 1 ≤ s) (hs : s ≤ m) (hf : f S (Vw s) = 1)
    (hV : (Vw s : Fin n → Bool) ∉ S) (hU : (Uw s : Fin n → Bool) ∉ S) :
    (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  have hnc := V_nonconst hn hs1 hs
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hf
  have mem : ∀ j, j < n → rot^[j] (Vw s : Fin n → Bool) ∈ G S → j = g := by
    intro j hj hjG
    have : j ∈ (Finset.range n).filter (fun j => rot^[j] (Vw s : Fin n → Bool) ∈ G S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjG⟩
    rw [hg] at this
    exact Finset.mem_singleton.mp this
  have hA := rotA_V hn hs1 hs
  have hU' := rotU_V hn hs1 hs
  have hB := rot_V hn hs1 hs
  have ha : n - 2 * s + 1 = (n - 2 * s) + 1 := rfl
  constructor
  · by_contra hAS
    have g_a : g = n - 2 * s := by
      symm; apply mem _ (by omega)
      rw [mem_G_iter, hA, ← ha, hU']; exact ⟨hAS, hU⟩
    have h := alt hS hnc (n - 2 * s + 1) (2 * s - 1) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show n - 2 * s + 1 + (2 * s - 1) = n by omega, rot_iter_n, hU'] at h
    have : ¬ Even (2 * s - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨s - 1, by omega⟩
    tauto
  · by_contra hBS
    have g_0 : g = 0 := by
      symm; apply mem 0 (by omega)
      rw [mem_G_iter, Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply, hB]
      exact ⟨hV, hBS⟩
    have h := alt hS hnc 1 (n - 2 * s) (fun j h1 h2 hj => by
      have := mem j (by omega) hj; omega)
    rw [show 1 + (n - 2 * s) = n - 2 * s + 1 by omega, hU', Function.iterate_one, hB] at h
    have : ¬ Even (n - 2 * s) := by rw [Nat.not_even_iff_odd]; exact ⟨m - s, by omega⟩
    tauto

/-- Lichiardopol's chain: A s and B s lie in S for every 1 ≤ s ≤ m. -/
lemma chain {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hz : (zw : Fin n → Bool) ∈ S) (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1) :
    ∀ s, 1 ≤ s → s ≤ m → (Aw s : Fin n → Bool) ∈ S ∧ (Bw s : Fin n → Bool) ∈ S := by
  intro s hs1 hs
  induction s, hs1 using Nat.le_induction with
  | base =>
    apply step hS hn le_rfl hs (hf 1 le_rfl hs)
    · intro h; exact hS _ hz _ h (adj_z_V1 hn)
    · intro h; exact hS _ h _ hz (adj_U1_z hn)
  | succ s hs1 ih =>
    obtain ⟨hA, hB⟩ := ih (by omega)
    apply step hS hn (by omega) hs (hf (s + 1) (by omega) hs)
    · intro h
      have := adj_B_V hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ hB _ h this
    · intro h
      have := adj_U_A hn (s := s + 1) (by omega) hs
      simp only [Nat.add_sub_cancel] at this
      exact hS _ h _ hA this

/-! Part 3: complement symmetry, the contradiction, and the counting theorem. -/

lemma cw_cw (u : Fin n → Bool) : cw (cw u) = u := by funext i; simp [cw]

lemma cw_injective : Function.Injective (cw : (Fin n → Bool) → (Fin n → Bool)) :=
  fun u v h => by rw [← cw_cw u, h, cw_cw]

lemma rot_cw (u : Fin n → Bool) : rot (cw u) = cw (rot u) := rfl

lemma rot_iter_cw (j : ℕ) (u : Fin n → Bool) : rot^[j] (cw u) = cw (rot^[j] u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rot_cw, ih]

lemma shifts_cw {u v : Fin n → Bool} (h : shiftsTo u v) : shiftsTo (cw u) (cw v) := by
  intro i hi; simp only [cw]; rw [h i hi]

lemma adj_cw {u v : Fin n → Bool} (h : deBruijnAdj (cw u) (cw v)) : deBruijnAdj u v := by
  refine ⟨fun e => h.1 (by rw [e]), ?_⟩
  rcases h.2 with h2 | h2
  · left; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this
  · right; have := shifts_cw h2; rwa [cw_cw, cw_cw] at this

def Sc (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := S.map ⟨cw, cw_injective⟩

lemma mem_Sc {S : Finset (Fin n → Bool)} {u : Fin n → Bool} : u ∈ Sc S ↔ cw u ∈ S := by
  simp only [Sc, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩; rwa [cw_cw]
  · intro h; exact ⟨cw u, h, cw_cw u⟩

lemma indep_Sc {S : Finset (Fin n → Bool)} (hS : isIndependent S) : isIndependent (Sc S) := by
  intro u hu v hv h
  rw [mem_Sc] at hu hv
  apply hS _ hu _ hv
  apply adj_cw
  rwa [cw_cw, cw_cw]

lemma f_Sc (S : Finset (Fin n → Bool)) (u : Fin n → Bool) : f (Sc S) u = f S (cw u) := by
  unfold f
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, mem_Sc, rot_iter_cw, rot_cw]

/-- Lichiardopol's contradiction: both constants plus single gaps on all chain orbits. -/
lemma no_tight {S : Finset (Fin n → Bool)} (hS : isIndependent S) {m : ℕ} (hn : n = 2 * m + 1)
    (hm : 1 ≤ m) (hz : (zw : Fin n → Bool) ∈ S) (ho : cw (zw : Fin n → Bool) ∈ S)
    (hf : ∀ s, 1 ≤ s → s ≤ m → f S (Vw s) = 1 ∧ f S (cw (Vw s)) = 1) : False := by
  have h1 := (chain hS hn hz (fun s a b => (hf s a b).1) m hm le_rfl).1
  have hz' : (zw : Fin n → Bool) ∈ Sc S := mem_Sc.mpr ho
  have h2 := (chain (indep_Sc hS) hn hz'
    (fun s a b => by rw [f_Sc]; exact (hf s a b).2) m hm le_rfl).1
  rw [mem_Sc] at h2
  exact hS _ h1 _ h2 (adj_A_cA hn)

lemma fixed_const {u : Fin n → Bool} (h : rot u = u) : u = zw ∨ u = cw zw := by
  have hall : ∀ i : Fin n, u i = u 0 := by
    intro i
    have := congrFun (Function.iterate_fixed h i.val) 0
    rw [rot_iter] at this
    rw [← this]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  cases h0 : u 0
  · left; funext i; rw [hall, h0]; rfl
  · right; funext i; rw [hall, h0]; rfl

lemma rot_zw : rot (zw : Fin n → Bool) = zw := rfl
lemma rot_ow : rot (cw zw : Fin n → Bool) = cw zw := rfl

lemma zw_ne_ow : (zw : Fin n → Bool) ≠ cw zw := by
  intro h; have := congrFun h 0; simp [zw, cw] at this

lemma fix_set : Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u) = {zw, cw zw} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fixed_const, by rintro (rfl | rfl) <;> rfl⟩

lemma card_nonconst :
    (Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)).card = 2 ^ n - 2 := by
  classical
  have h2 : (Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u)).card = 2 := by
    rw [fix_set, Finset.card_pair zw_ne_ow]
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun u => rot u ≠ u)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

lemma f_const {S : Finset (Fin n → Bool)} {u : Fin n → Bool} (h : rot u = u) (hu : u ∉ S) :
    f S u = n := by
  unfold f
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j _
  rw [Function.iterate_fixed h, G, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hu, by rwa [h]⟩

/-- The counting theorem: 2 |S| + c ≤ 2^n + 1 from a lower bound P on orbit gaps. -/
theorem count_bound {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (P : (Fin n → Bool) → ℕ)
    (hP : ∀ S : Finset (Fin n → Bool), isIndependent S → ∀ u, rot u ≠ u → P u ≤ f S u)
    (hsum : n * c ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u), P u)
    (hsp : ∀ s, 1 ≤ s → s ≤ m → P (Vw s) = 1 ∧ P (cw (Vw s)) = 1)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
  set K := S.filter (fun u => rot u = u)
  have hgap : 2 * S.card + (G S).card ≤ 2 ^ n + K.card := gap_identity hS
  have hsf := sum_f S
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun u => rot u ≠ u) (f S)
  have hNC : ∑ u ∈ NC, P u ≤ ∑ u ∈ NC, f S u :=
    Finset.sum_le_sum (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)
  have hK : K ⊆ {zw, cw zw} := by
    intro u hu
    rcases fixed_const (Finset.mem_filter.mp hu).2 with h | h <;> simp [h]
  have hKc : K.card ≤ 2 := (Finset.card_le_card hK).trans Finset.card_le_two
  have hzK : (zw : Fin n → Bool) ∈ K ↔ (zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_zw]
  have hoK : (cw zw : Fin n → Bool) ∈ K ↔ (cw zw : Fin n → Bool) ∈ S := by
    simp [K, Finset.mem_filter, rot_ow]
  have hKcard : K.card = (if (zw : Fin n → Bool) ∈ S then 1 else 0) +
      (if (cw zw : Fin n → Bool) ∈ S then 1 else 0) := by
    have : K = ({zw, cw zw} : Finset (Fin n → Bool)).filter (fun u => u ∈ S) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, K]
      constructor
      · rintro ⟨hu, hr⟩
        exact ⟨fixed_const hr, hu⟩
      · rintro ⟨h | h, hu⟩ <;> subst h <;> exact ⟨hu, rfl⟩
    rw [this, Finset.filter_insert, Finset.filter_singleton]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
      simp [hz, ho, zw_ne_ow]
  have hconst : n * (2 - K.card) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => ¬ rot u ≠ u), f S u := by
    rw [fix_set, Finset.sum_pair zw_ne_ow, hKcard]
    by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S
    · simp [hz, ho]
    · rw [f_const rot_ow ho]; simp [hz, ho]
    · rw [f_const rot_zw hz]; simp [hz, ho]
    · rw [f_const rot_zw hz, f_const rot_ow ho]; simp [hz, ho]; omega
  have hG : n * (c + (2 - K.card)) ≤ n * (G S).card := by
    rw [mul_add, ← hsf, ← hsplit]
    exact Nat.add_le_add (hsum.trans hNC) hconst
  have hG' : c + (2 - K.card) ≤ (G S).card := Nat.le_of_mul_le_mul_left hG (by omega)
  by_cases hk : K.card = 2
  · have hz : (zw : Fin n → Bool) ∈ S ∧ (cw zw : Fin n → Bool) ∈ S := by
      rw [hKcard] at hk
      by_cases hz : (zw : Fin n → Bool) ∈ S <;> by_cases ho : (cw zw : Fin n → Bool) ∈ S <;>
        simp [hz, ho] at hk ⊢
    by_contra hlt
    push Not at hlt
    have hGc : (G S).card = c := by omega
    have hsumeq : ∑ u ∈ NC, f S u = ∑ u ∈ NC, P u := by
      have : ∑ u ∈ NC, f S u ≤ n * c := by
        rw [← hGc, ← hsf, ← hsplit]; exact Nat.le_add_right _ _
      exact le_antisymm (this.trans hsum) hNC
    have hpt := (Finset.sum_eq_sum_iff_of_le
      (fun u hu => hP S hS u (Finset.mem_filter.mp hu).2)).mp hsumeq.symm
    apply no_tight hS hn hm hz.1 hz.2
    intro s hs1 hs
    have hv : (Vw s : Fin n → Bool) ∈ NC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, V_nonconst hn hs1 hs⟩
    have hcv : cw (Vw s : Fin n → Bool) ∈ NC := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rot_cw]; intro h; exact V_nonconst hn hs1 hs (cw_injective h)
    exact ⟨(hpt _ hv).symm.trans (hsp s hs1 hs).1, (hpt _ hcv).symm.trans (hsp s hs1 hs).2⟩
  · omega

/-- From the counting theorem to the independence number. -/
theorem indep_le {T : ℕ} (h : ∀ S : Finset (Fin n → Bool), isIndependent S → S.card ≤ T) :
    indepNum n ≤ T := by
  apply csSup_le
  · exact ⟨0, ∅, fun u hu => absurd hu (Finset.notMem_empty u), rfl⟩
  · rintro k ⟨S, hS, rfl⟩; exact h S hS

/-! Part 4: orbit-count lower bounds. Periodic extension of a word of length d. -/

def ext (d : ℕ) [NeZero d] (v : Fin d → Bool) : Fin n → Bool :=
  fun i => v ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩

lemma ext_per (d : ℕ) [NeZero d] (hd : d ∣ n) (v : Fin d → Bool) :
    rot^[d] (ext d v : Fin n → Bool) = ext d v := by
  funext i
  rw [rot_iter]
  simp only [ext]
  congr 2
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]

lemma ext_injective (d : ℕ) [NeZero d] (hd : d ≤ n) :
    Function.Injective (ext d : (Fin d → Bool) → (Fin n → Bool)) := by
  intro v w h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simp only [ext, Nat.mod_eq_of_lt i.isLt] at this
  exact this

lemma ext_nonconst (d : ℕ) [NeZero d] (hd : d ≤ n) {v : Fin d → Bool} (hv : rot v ≠ v) :
    rot (ext d v : Fin n → Bool) ≠ ext d v := by
  intro h
  apply hv
  rcases fixed_const h with h1 | h1
  · have : v = zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl
  · have : v = cw zw := ext_injective d hd (by rw [h1]; rfl)
    rw [this]; rfl

/-- At least 2^d - 2 non-constant words of length n are fixed by rot^d (d ∣ n). -/
lemma card_periodic (d : ℕ) [NeZero d] (hd : d ∣ n) :
    2 ^ d - 2 ≤ (Finset.univ.filter
      (fun u : Fin n → Bool => rot u ≠ u ∧ rot^[d] u = u)).card := by
  classical
  have hdn : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hd
  rw [← card_nonconst (n := d)]
  rw [← Finset.card_image_of_injective _ (ext_injective d hdn)]
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨ext_nonconst d hdn hv, ext_per d hd v⟩

lemma not_both {u : Fin n → Bool} {p q k : ℕ} (hp : rot^[p] u = u) (hq : rot^[q] u = u)
    (hk : k * p = q + 1) : rot u = u := by
  have h1 : rot^[k * p] u = u := by
    rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed hp k
  rw [hk, Function.iterate_succ_apply', hq] at h1
  exact h1

/-- Prime-order case: one gap per non-constant orbit. -/
theorem prime_case {m c : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (hc : n * c ≤ 2 ^ n - 2)
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  apply count_bound hn hm (fun _ => 1) _ _ (fun _ _ _ => ⟨rfl, rfl⟩) S hS
  · intro S hS u hu
    exact f_ge hS hu (rot_iter_n u) (by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩)
      (Nat.mul_one n).symm
  · rw [Finset.sum_const, smul_eq_mul, mul_one, card_nonconst]; exact hc

/-- Composite odd order n = p q = r t with proper divisors p, r: orbits of period p and r
carry extra gaps. -/
theorem composite_case {m c p q r t : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m)
    [NeZero p] [NeZero r] (hpq : n = p * q) (hrt : n = r * t)
    (hboth : ∀ u : Fin n → Bool, rot^[p] u = u → rot^[r] u = u → rot u = u)
    (hp : ¬ Even p) (hr : ¬ Even r) (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hc : n * c ≤ (2 ^ n - 2) + (q - 1) * (2 ^ p - 2) + (t - 1) * (2 ^ r - 2))
    (hsp : ∀ s, 1 ≤ s → s ≤ m →
      rot^[p] (Vw s : Fin n → Bool) ≠ Vw s ∧ rot^[r] (Vw s : Fin n → Bool) ≠ Vw s ∧
      rot^[p] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s) ∧
      rot^[r] (cw (Vw s) : Fin n → Bool) ≠ cw (Vw s))
    (S : Finset (Fin n → Bool)) (hS : isIndependent S) : 2 * S.card + c ≤ 2 ^ n + 1 := by
  classical
  let P : (Fin n → Bool) → ℕ := fun u =>
    if rot^[p] u = u then q else if rot^[r] u = u then t else 1
  apply count_bound hn hm P _ _ _ S hS
  · intro S hS u hu
    have hodd : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨m, hn⟩
    simp only [P]
    split_ifs with h1 h2
    · exact f_ge hS hu h1 hp hpq
    · exact f_ge hS hu h2 hr hrt
    · exact f_ge hS hu (rot_iter_n u) hodd (Nat.mul_one n).symm
  · set NC := Finset.univ.filter (fun u : Fin n → Bool => rot u ≠ u)
    have hpt : ∀ u ∈ NC, 1 + (q - 1) * (if rot^[p] u = u then 1 else 0) +
        (t - 1) * (if rot^[r] u = u then 1 else 0) ≤ P u := by
      intro u hu
      have hnc := (Finset.mem_filter.mp hu).2
      simp only [P]
      by_cases h1 : rot^[p] u = u <;> by_cases h2 : rot^[r] u = u
      · exact absurd (hboth u h1 h2) hnc
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
      · simp [h1, h2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one,
      card_nonconst, Finset.filter_filter, Finset.filter_filter] at hs
    have hP1 := card_periodic p (n := n) ⟨q, hpq⟩
    have hR1 := card_periodic r (n := n) ⟨t, hrt⟩
    simp only [Nat.cast_id] at hs
    have e1 := Nat.mul_le_mul_left (q - 1) hP1
    have e2 := Nat.mul_le_mul_left (t - 1) hR1
    omega
  · intro s hs1 hs
    obtain ⟨a1, a2, a3, a4⟩ := hsp s hs1 hs
    simp [P, a1, a2, a3, a4]

end A006946H1

open OMA.S_oeis_a006946 A006946H1 in
theorem A006946H1_all_bounds :
    indepNum 3 ≤ 3 ∧ indepNum 5 ≤ 13 ∧ indepNum 7 ≤ 55 ∧ indepNum 9 ≤ 227 ∧
    indepNum 11 ≤ 931 ∧ indepNum 13 ≤ 3781 ∧ indepNum 15 ≤ 15289 ∧ indepNum 17 ≤ 61681 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply indep_le; intro S hS
    have := prime_case (n := 3) (m := 1) (c := 2) rfl le_rfl (by norm_num) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := prime_case (n := 5) (m := 2) (c := 6) rfl (by norm_num) (by norm_num) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := prime_case (n := 7) (m := 3) (c := 18) rfl (by norm_num) (by norm_num) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := composite_case (n := 9) (m := 4) (c := 58) (p := 3) (q := 3) (r := 1) (t := 9)
      rfl (by norm_num) rfl rfl (fun u _ h => by simpa using h) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by
        intro s hs1 hs
        interval_cases s <;> decide) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := prime_case (n := 11) (m := 5) (c := 186) rfl (by norm_num) (by norm_num) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := prime_case (n := 13) (m := 6) (c := 630) rfl (by norm_num) (by norm_num) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := composite_case (n := 15) (m := 7) (c := 2190) (p := 3) (q := 5) (r := 5) (t := 3)
      rfl (by norm_num) rfl rfl (fun u h1 h2 => not_both h1 h2 (k := 2) (by norm_num)) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by
        intro s hs1 hs
        interval_cases s <;> decide) S hS
    norm_num at this; omega
  · apply indep_le; intro S hS
    have := prime_case (n := 17) (m := 8) (c := 7710) rfl (by norm_num) (by norm_num) S hS
    norm_num at this; omega

theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R1.H1 := A006946H1_all_bounds
