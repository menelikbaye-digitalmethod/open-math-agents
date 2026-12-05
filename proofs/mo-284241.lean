import OMAStatements.S_mo_284241
import Mathlib


namespace P284241

lemma op_eq_tbl {N : ℕ} (hN : 0 < N) (op T : Fin N → Fin N → Fin N)
    (h1 : ∀ k : Fin N, ((op k ⟨0, hN⟩ : Fin N) : ℕ) = ((k : ℕ) + 1) % N)
    (h2 : ∀ x y z : Fin N, op x (op y z) = op (op x y) (op x z))
    (hT0 : ∀ k : Fin N, ((T k ⟨0, hN⟩ : Fin N) : ℕ) = ((k : ℕ) + 1) % N)
    (hTlast : ∀ x : Fin N, x.val + 1 = N → ∀ y, T x y = y)
    (hTrec : ∀ x y : Fin N, ∀ hx : x.val + 1 < N, ∀ hy : y.val + 1 < N,
      T x ⟨y.val + 1, hy⟩ = T (T x y) ⟨x.val + 1, hx⟩ ∧ x < T x y) :
    ∀ x y, op x y = T x y := by
  have hsucc : ∀ y : Fin N, ∀ hy : y.val + 1 < N, op y ⟨0, hN⟩ = ⟨y.val + 1, hy⟩ := by
    intro y hy; apply Fin.ext; rw [h1]; exact Nat.mod_eq_of_lt hy
  -- the last row is the identity
  have hlast : ∀ x : Fin N, x.val + 1 = N → ∀ y, op x y = y := by
    intro x hx y
    have h0 : op x ⟨0, hN⟩ = ⟨0, hN⟩ := by
      apply Fin.ext; rw [h1]; simp [hx]
    obtain ⟨yv, hy⟩ := y
    induction yv with
    | zero => exact h0
    | succ k ih =>
      have ih' := ih (by omega)
      have e := hsucc ⟨k, by omega⟩ (by simp; omega)
      rw [← e, h2, ih', h0, e]
  have main : ∀ m : ℕ, ∀ x : Fin N, N - 1 - x.val = m → ∀ y, op x y = T x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hxm y
      by_cases hx : x.val + 1 = N
      · rw [hlast x hx, hTlast x hx]
      · have hx' : x.val + 1 < N := by omega
        obtain ⟨yv, hy⟩ := y
        induction yv with
        | zero => apply Fin.ext; rw [h1, hT0]
        | succ k ihk =>
          have ihk' := ihk (by omega)
          have e := hsucc ⟨k, by omega⟩ (by simp; omega)
          obtain ⟨hr, hlt⟩ := hTrec x ⟨k, by omega⟩ hx' (by simp; omega)
          have e0 : op x ⟨0, hN⟩ = ⟨x.val + 1, hx'⟩ := hsucc x hx'
          have hlt' : x.val < (T x ⟨k, by omega⟩).val := hlt
          calc op x ⟨k + 1, hy⟩ = op x (op ⟨k, by omega⟩ ⟨0, hN⟩) := by rw [e]
            _ = op (op x ⟨k, by omega⟩) (op x ⟨0, hN⟩) := h2 _ _ _
            _ = op (T x ⟨k, by omega⟩) ⟨x.val + 1, hx'⟩ := by rw [ihk', e0]
            _ = T (T x ⟨k, by omega⟩) ⟨x.val + 1, hx'⟩ :=
                ih (N - 1 - (T x ⟨k, by omega⟩).val) (by omega) _ rfl _
            _ = T x ⟨k + 1, hy⟩ := hr.symm
  exact fun x y => main _ x rfl y

section
variable {N : ℕ} (T : Fin N → Fin N → Fin N)

abbrev Compat (σ : Equiv.Perm (Fin N)) : Prop := ∀ x y z, σ y ≤ σ z → σ (T x y) ≤ σ (T x z)

lemma step {σ : Equiv.Perm (Fin N)} (h : Compat T σ) {x y z : Fin N} (hne : T x y ≠ T x z) :
    σ y < σ z ↔ σ (T x y) < σ (T x z) := by
  constructor
  · intro hlt; exact lt_of_le_of_ne (h x y z hlt.le) (fun e => hne (σ.injective e))
  · intro hlt; by_contra hc; push Not at hc; exact absurd (h x z y hc) (not_le.mpr hlt)

def Agree (σ σ' : Equiv.Perm (Fin N)) (y z : Fin N) : Prop := (σ y < σ z ↔ σ' y < σ' z)

lemma agree_flip {σ σ' : Equiv.Perm (Fin N)} {y z : Fin N} (hne : y ≠ z) (h : Agree σ σ' y z) :
    Agree σ σ' z y := by
  have h1 : σ y ≠ σ z := fun e => hne (σ.injective e)
  have h2 : σ' y ≠ σ' z := fun e => hne (σ'.injective e)
  unfold Agree at *
  constructor
  · intro hl
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact absurd (h.mpr h3) (not_lt.mpr hl.le)
    · exact h3
  · intro hl
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · exact absurd (h.mp h3) (not_lt.mpr hl.le)
    · exact h3

lemma perm_eq_of_agree {σ σ' : Equiv.Perm (Fin N)} (h : ∀ y z, Agree σ σ' y z) : σ = σ' := by
  have hm : StrictMono (fun a => σ' (σ.symm a)) := by
    intro a b hab
    have := (h (σ.symm a) (σ.symm b)).mp (by simpa using hab)
    exact this
  have hs : Function.Surjective (fun a => σ' (σ.symm a)) := fun b => ⟨σ (σ'.symm b), by simp⟩
  have e := Subsingleton.elim (StrictMono.orderIsoOfSurjective _ hm hs) (OrderIso.refl _)
  ext y
  have := congrArg (fun f : Fin N ≃o Fin N => f (σ y)) e
  simp only [StrictMono.coe_orderIsoOfSurjective, OrderIso.refl_apply,
    Equiv.symm_apply_apply] at this
  rw [this]

/-- the certificate check: every ordered pair is a root or has a parent of smaller depth. -/
def CertOK (isRoot : Fin N → Fin N → Bool) (par : Fin N → Fin N → Fin N × Fin N × Fin N)
    (dep : Fin N → Fin N → ℕ) : Prop :=
  ∀ y z : Fin N, y ≠ z → isRoot y z = true ∨
    ((par y z).2.1 ≠ (par y z).2.2 ∧ dep (par y z).2.1 (par y z).2.2 < dep y z ∧
      ((T (par y z).1 y = (par y z).2.1 ∧ T (par y z).1 z = (par y z).2.2) ∨
       (T (par y z).1 (par y z).2.1 = y ∧ T (par y z).1 (par y z).2.2 = z) ∨
       ((par y z).2.1 = z ∧ (par y z).2.2 = y)))

lemma all_agree (isRoot : Fin N → Fin N → Bool) (par : Fin N → Fin N → Fin N × Fin N × Fin N)
    (dep : Fin N → Fin N → ℕ) (hC : CertOK T isRoot par dep) {σ σ' : Equiv.Perm (Fin N)}
    (hc : Compat T σ) (hc' : Compat T σ') (hr : ∀ y z, isRoot y z = true → Agree σ σ' y z) :
    ∀ y z, Agree σ σ' y z := by
  have key : ∀ d, ∀ y z, dep y z = d → y ≠ z → Agree σ σ' y z := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro y z hd hne
      rcases hC y z hne with h | ⟨hne', hlt, hedge⟩
      · exact hr y z h
      · have hp := ih _ (hd ▸ hlt) _ _ rfl hne'
        rcases hedge with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have hTne : T (par y z).1 y ≠ T (par y z).1 z := by rw [e1, e2]; exact hne'
          unfold Agree at hp ⊢
          rw [step T hc hTne, step T hc' hTne, e1, e2]; exact hp
        · have hTne : T (par y z).1 (par y z).2.1 ≠ T (par y z).1 (par y z).2.2 := by
            rw [e1, e2]; exact hne
          unfold Agree at hp ⊢
          rw [step T hc hTne, step T hc' hTne, e1, e2] at hp; exact hp
        · rw [e1, e2] at hp
          exact agree_flip (Ne.symm hne) hp
  intro y z
  by_cases hyz : y = z
  · subst hyz; unfold Agree; simp
  · exact key _ y z rfl hyz

lemma card_le (c : ℕ) (r1 r2 : Fin c → Fin N) (isRoot : Fin N → Fin N → Bool)
    (par : Fin N → Fin N → Fin N × Fin N × Fin N) (dep : Fin N → Fin N → ℕ)
    (hC : CertOK T isRoot par dep)
    (hroot : ∀ y z, isRoot y z = true → ∃ i, r1 i = y ∧ r2 i = z) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => Compat T σ)).card ≤ 2 ^ c := by
  classical
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
      Compat T σ)) (t := (Finset.univ : Finset (Fin c → Bool)))
    (fun σ i => decide (σ (r1 i) < σ (r2 i))) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (by
      intro σ hσ σ' hσ' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ hσ'
      apply perm_eq_of_agree
      refine all_agree T isRoot par dep hC hσ hσ' fun y z hyz => ?_
      obtain ⟨i, rfl, rfl⟩ := hroot y z hyz
      have := congrFun he i
      simp only [decide_eq_decide] at this
      exact this)
  simpa using this

lemma compat_of_consec (σ : Equiv.Perm (Fin (N + 1)))
    (T : Fin (N + 1) → Fin (N + 1) → Fin (N + 1))
    (h : ∀ x, ∀ i : Fin N, σ (T x (σ.symm i.castSucc)) ≤ σ (T x (σ.symm i.succ))) :
    Compat T σ := by
  intro x y z hyz
  have hm : Monotone (fun a => σ (T x (σ.symm a))) := Fin.monotone_iff_le_succ.mpr (h x)
  have := hm hyz
  simpa using this

end

/-- a function on Fin (M+1) read off a list. -/
def F (M : ℕ) (l : List ℕ) : Fin (M + 1) → Fin (M + 1) :=
  fun y => ⟨l.getD y 0 % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩

def TF (M : ℕ) (Tl : List (List ℕ)) : Fin (M + 1) → Fin (M + 1) → Fin (M + 1) :=
  fun x y => ⟨(Tl.getD x []).getD y 0 % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩

def permOK (M : ℕ) (rk ord : List ℕ) : Bool :=
  (List.range (M + 1)).all fun y => (ord.getD (rk.getD y 0 % (M + 1)) 0 % (M + 1) == y)

def chk (M : ℕ) (Tl : List (List ℕ)) (rk ord : List ℕ) : Bool :=
  permOK M rk ord && (List.range (M + 1)).all fun x => (List.range M).all fun i =>
    decide (rk.getD ((Tl.getD x []).getD (ord.getD i 0 % (M + 1)) 0 % (M + 1)) 0 % (M + 1) ≤
      rk.getD ((Tl.getD x []).getD (ord.getD (i + 1) 0 % (M + 1)) 0 % (M + 1)) 0 % (M + 1))

lemma leftinv (M : ℕ) (rk ord : List ℕ) (h : permOK M rk ord = true) :
    ∀ y, F M ord (F M rk y) = y := by
  intro y
  unfold permOK at h
  rw [List.all_eq_true] at h
  have := h y.val (List.mem_range.mpr y.isLt)
  apply Fin.ext
  simp only [F]
  simpa using this

lemma bij (M : ℕ) (rk ord : List ℕ) (h : permOK M rk ord = true) :
    Function.Bijective (F M rk) :=
  Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (leftinv M rk ord h))

noncomputable def mkPerm (M : ℕ) (rk ord : List ℕ) (h : permOK M rk ord = true) :
    Equiv.Perm (Fin (M + 1)) := Equiv.ofBijective _ (bij M rk ord h)

lemma mkPerm_symm (M : ℕ) (rk ord : List ℕ) (h : permOK M rk ord = true) (i : Fin (M + 1)) :
    (mkPerm M rk ord h).symm i = F M ord i := by
  apply (mkPerm M rk ord h).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨y, rfl⟩ := (bij M rk ord h).2 i
  show F M rk y = F M rk (F M ord (F M rk y))
  rw [leftinv M rk ord h]

lemma compat_of_chk (M : ℕ) (Tl : List (List ℕ)) (rk ord : List ℕ)
    (h : chk M Tl rk ord = true) :
    ∃ hp : permOK M rk ord = true, Compat (TF M Tl) (mkPerm M rk ord hp) := by
  unfold chk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  refine ⟨hp, compat_of_consec _ _ fun x i => ?_⟩
  rw [mkPerm_symm, mkPerm_symm]
  rw [List.all_eq_true] at h
  have := h x.val (List.mem_range.mpr x.isLt)
  rw [List.all_eq_true] at this
  have := this i.val (List.mem_range.mpr i.isLt)
  rw [decide_eq_true_eq] at this
  show (F M rk (TF M Tl x (F M ord i.castSucc))).val ≤ (F M rk (TF M Tl x (F M ord i.succ))).val
  simp only [F, TF, Fin.val_castSucc, Fin.val_succ]
  exact this

def code (M : ℕ) (rk : List ℕ) : List ℕ := (List.range (M + 1)).map fun y => rk.getD y 0 % (M + 1)

lemma card_ge (M : ℕ) (Tl : List (List ℕ)) (L : List (List ℕ × List ℕ))
    (hL : L.all (fun p => chk M Tl p.1 p.2) = true) (hnd : (L.map fun p => code M p.1).Nodup) :
    L.length ≤ (Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + 1)) =>
      Compat (TF M Tl) σ)).card := by
  classical
  rw [List.all_eq_true] at hL
  have hc : ∀ j : Fin L.length, chk M Tl (L.get j).1 (L.get j).2 = true :=
    fun j => hL _ (List.get_mem L j)
  let g : Fin L.length → Equiv.Perm (Fin (M + 1)) := fun j =>
    mkPerm M (L.get j).1 (L.get j).2 (compat_of_chk M Tl _ _ (hc j)).1
  have hg : Function.Injective g := by
    intro i j hij
    have hF : F M (L.get i).1 = F M (L.get j).1 := by
      have := congrArg (fun σ : Equiv.Perm (Fin (M + 1)) => (σ : Fin (M + 1) → Fin (M + 1))) hij
      simpa [g, mkPerm] using this
    have hcode : code M (L.get i).1 = code M (L.get j).1 := by
      unfold code
      apply List.map_congr_left
      intro y hy
      have := congrArg Fin.val (congrFun hF ⟨y, List.mem_range.mp hy⟩)
      simpa [F] using this
    have := (List.Nodup.get_inj_iff hnd (i := ⟨i, by simp⟩) (j := ⟨j, by simp⟩)).mp (by simpa using hcode)
    exact Fin.ext (by simpa using this)
  have himg : Finset.univ.image g ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + 1)) =>
      Compat (TF M Tl) σ) := by
    intro σ hσ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (compat_of_chk M Tl _ _ (hc j)).2
  have := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at this
  exact this


def Tl0 : List (List ℕ) := [[0]]
def RL0 : List (List Bool) := [[false]]
def PL0 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0)]]
def DL0 : List (List ℕ) := [[0]]
def R1L0 : List ℕ := []
def R2L0 : List ℕ := []
def L0_0 : List (List ℕ × List ℕ) := [([0], [0])]
set_option maxHeartbeats 10000000 in
theorem chk0_0 : L0_0.all (fun p => chk 0 Tl0 p.1 p.2) = true := by decide
def L0 : List (List ℕ × List ℕ) := L0_0

set_option maxRecDepth 100000 in
theorem chkall0 : L0.all (fun p => chk 0 Tl0 p.1 p.2) = true := by
  simp only [L0, List.all_append, chk0_0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup0 : (L0.map fun p => code 0 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len0 : L0.length = 2 ^ 0 := by decide

set_option maxHeartbeats 10000000 in
theorem cert0 : CertOK (TF 0 Tl0) (fun y z => (RL0.getD y []).getD z false)
    (fun y z => (F 0 (((PL0.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 0 (((PL0.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 0 (((PL0.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL0.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots0 : ∀ y z : Fin 1, (RL0.getD y []).getD z false = true →
    ∃ i : Fin 0, F 0 R1L0 ⟨i.val % 1, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 0 R2L0 ⟨i.val % 1, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl0 : (∀ k : Fin 1, ((TF 0 Tl0 k ⟨0, by norm_num⟩ : Fin 1) : ℕ) = ((k : ℕ) + 1) % 1) ∧
    (∀ x : Fin 1, x.val + 1 = 1 → ∀ y, TF 0 Tl0 x y = y) ∧
    (∀ x y : Fin 1, ∀ hx : x.val + 1 < 1, ∀ hy : y.val + 1 < 1,
      TF 0 Tl0 x ⟨y.val + 1, hy⟩ = TF 0 Tl0 (TF 0 Tl0 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 0 Tl0 x y) := by decide


theorem final0 (op : Fin (2 ^ 0) → Fin (2 ^ 0) → Fin (2 ^ 0))
    (h1 : ∀ k : Fin (2 ^ 0), ((op k ⟨0, Nat.two_pow_pos 0⟩ : Fin (2 ^ 0)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 0)
    (h2 : ∀ x y z : Fin (2 ^ 0), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 0 op = [1, 2, 4, 8, 64, 128].getD 0 0 := by
  have hop : ∀ x y, op x y = TF 0 Tl0 x y :=
    op_eq_tbl (N := 1) (by norm_num) op (TF 0 Tl0) h1 h2 tbl0.1 tbl0.2.1 tbl0.2.2
  have hop' : op = TF 0 Tl0 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 0 0 = 2 ^ 0 by rfl]
  apply le_antisymm
  · exact card_le (TF 0 Tl0) 0 (fun i => F 0 R1L0 ⟨i.val % 1, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 0 R2L0 ⟨i.val % 1, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert0 roots0
  · have := card_ge 0 Tl0 L0 chkall0 nodup0
    rw [len0] at this
    exact this

def Tl1 : List (List ℕ) := [[1, 1], [0, 1]]
def RL1 : List (List Bool) := [[false, true], [false, false]]
def PL1 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0), (0, 0, 1)], [(0, 0, 1), (0, 0, 0)]]
def DL1 : List (List ℕ) := [[0, 0], [1, 0]]
def R1L1 : List ℕ := [0]
def R2L1 : List ℕ := [1]
def L1_0 : List (List ℕ × List ℕ) := [([0, 1], [0, 1]), ([1, 0], [1, 0])]
set_option maxHeartbeats 10000000 in
theorem chk1_0 : L1_0.all (fun p => chk 1 Tl1 p.1 p.2) = true := by decide
def L1 : List (List ℕ × List ℕ) := L1_0

set_option maxRecDepth 100000 in
theorem chkall1 : L1.all (fun p => chk 1 Tl1 p.1 p.2) = true := by
  simp only [L1, List.all_append, chk1_0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup1 : (L1.map fun p => code 1 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len1 : L1.length = 2 ^ 1 := by decide

set_option maxHeartbeats 10000000 in
theorem cert1 : CertOK (TF 1 Tl1) (fun y z => (RL1.getD y []).getD z false)
    (fun y z => (F 1 (((PL1.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 1 (((PL1.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 1 (((PL1.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL1.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots1 : ∀ y z : Fin 2, (RL1.getD y []).getD z false = true →
    ∃ i : Fin 1, F 1 R1L1 ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 1 R2L1 ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl1 : (∀ k : Fin 2, ((TF 1 Tl1 k ⟨0, by norm_num⟩ : Fin 2) : ℕ) = ((k : ℕ) + 1) % 2) ∧
    (∀ x : Fin 2, x.val + 1 = 2 → ∀ y, TF 1 Tl1 x y = y) ∧
    (∀ x y : Fin 2, ∀ hx : x.val + 1 < 2, ∀ hy : y.val + 1 < 2,
      TF 1 Tl1 x ⟨y.val + 1, hy⟩ = TF 1 Tl1 (TF 1 Tl1 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 1 Tl1 x y) := by decide


theorem final1 (op : Fin (2 ^ 1) → Fin (2 ^ 1) → Fin (2 ^ 1))
    (h1 : ∀ k : Fin (2 ^ 1), ((op k ⟨0, Nat.two_pow_pos 1⟩ : Fin (2 ^ 1)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 1)
    (h2 : ∀ x y z : Fin (2 ^ 1), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 1 op = [1, 2, 4, 8, 64, 128].getD 1 0 := by
  have hop : ∀ x y, op x y = TF 1 Tl1 x y :=
    op_eq_tbl (N := 2) (by norm_num) op (TF 1 Tl1) h1 h2 tbl1.1 tbl1.2.1 tbl1.2.2
  have hop' : op = TF 1 Tl1 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 1 0 = 2 ^ 1 by rfl]
  apply le_antisymm
  · exact card_le (TF 1 Tl1) 1 (fun i => F 1 R1L1 ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 1 R2L1 ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert1 roots1
  · have := card_ge 1 Tl1 L1 chkall1 nodup1
    rw [len1] at this
    exact this

def Tl2 : List (List ℕ) := [[1, 3, 1, 3], [2, 3, 2, 3], [3, 3, 3, 3], [0, 1, 2, 3]]
def RL2 : List (List Bool) := [[false, false, true, false], [false, false, false, true], [false, false, false, false], [false, false, false, false]]
def PL2 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0), (0, 1, 3), (0, 0, 2), (0, 1, 3)], [(0, 3, 1), (0, 0, 0), (0, 3, 1), (0, 1, 3)], [(0, 0, 2), (0, 1, 3), (0, 0, 0), (0, 1, 3)], [(0, 3, 1), (0, 1, 3), (0, 3, 1), (0, 0, 0)]]
def DL2 : List (List ℕ) := [[0, 1, 0, 1], [2, 0, 2, 0], [1, 1, 0, 1], [2, 1, 2, 0]]
def R1L2 : List ℕ := [0, 1]
def R2L2 : List ℕ := [2, 3]
def L2_0 : List (List ℕ × List ℕ) := [([0, 2, 1, 3], [0, 2, 1, 3]), ([1, 2, 0, 3], [2, 0, 1, 3]), ([2, 1, 3, 0], [3, 1, 0, 2]), ([3, 1, 2, 0], [3, 1, 2, 0])]
set_option maxHeartbeats 10000000 in
theorem chk2_0 : L2_0.all (fun p => chk 3 Tl2 p.1 p.2) = true := by decide
def L2 : List (List ℕ × List ℕ) := L2_0

set_option maxRecDepth 100000 in
theorem chkall2 : L2.all (fun p => chk 3 Tl2 p.1 p.2) = true := by
  simp only [L2, List.all_append, chk2_0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup2 : (L2.map fun p => code 3 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len2 : L2.length = 2 ^ 2 := by decide

set_option maxHeartbeats 10000000 in
theorem cert2 : CertOK (TF 3 Tl2) (fun y z => (RL2.getD y []).getD z false)
    (fun y z => (F 3 (((PL2.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 3 (((PL2.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 3 (((PL2.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL2.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots2 : ∀ y z : Fin 4, (RL2.getD y []).getD z false = true →
    ∃ i : Fin 2, F 3 R1L2 ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 3 R2L2 ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl2 : (∀ k : Fin 4, ((TF 3 Tl2 k ⟨0, by norm_num⟩ : Fin 4) : ℕ) = ((k : ℕ) + 1) % 4) ∧
    (∀ x : Fin 4, x.val + 1 = 4 → ∀ y, TF 3 Tl2 x y = y) ∧
    (∀ x y : Fin 4, ∀ hx : x.val + 1 < 4, ∀ hy : y.val + 1 < 4,
      TF 3 Tl2 x ⟨y.val + 1, hy⟩ = TF 3 Tl2 (TF 3 Tl2 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 3 Tl2 x y) := by decide


theorem final2 (op : Fin (2 ^ 2) → Fin (2 ^ 2) → Fin (2 ^ 2))
    (h1 : ∀ k : Fin (2 ^ 2), ((op k ⟨0, Nat.two_pow_pos 2⟩ : Fin (2 ^ 2)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 2)
    (h2 : ∀ x y z : Fin (2 ^ 2), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 2 op = [1, 2, 4, 8, 64, 128].getD 2 0 := by
  have hop : ∀ x y, op x y = TF 3 Tl2 x y :=
    op_eq_tbl (N := 4) (by norm_num) op (TF 3 Tl2) h1 h2 tbl2.1 tbl2.2.1 tbl2.2.2
  have hop' : op = TF 3 Tl2 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 2 0 = 2 ^ 2 by rfl]
  apply le_antisymm
  · exact card_le (TF 3 Tl2) 2 (fun i => F 3 R1L2 ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 3 R2L2 ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert2 roots2
  · have := card_ge 3 Tl2 L2 chkall2 nodup2
    rw [len2] at this
    exact this

def Tl3 : List (List ℕ) := [[1, 3, 5, 7, 1, 3, 5, 7], [2, 3, 6, 7, 2, 3, 6, 7], [3, 7, 3, 7, 3, 7, 3, 7], [4, 5, 6, 7, 4, 5, 6, 7], [5, 7, 5, 7, 5, 7, 5, 7], [6, 7, 6, 7, 6, 7, 6, 7], [7, 7, 7, 7, 7, 7, 7, 7], [0, 1, 2, 3, 4, 5, 6, 7]]
def RL3 : List (List Bool) := [[false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false]]
def PL3 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0), (2, 3, 7), (1, 2, 6), (2, 3, 7), (0, 0, 4), (2, 3, 7), (1, 2, 6), (2, 3, 7)], [(2, 7, 3), (0, 0, 0), (2, 7, 3), (0, 3, 7), (2, 7, 3), (0, 0, 2), (2, 7, 3), (0, 3, 7)], [(1, 6, 2), (2, 3, 7), (0, 0, 0), (2, 3, 7), (1, 6, 2), (2, 3, 7), (0, 2, 6), (2, 3, 7)], [(2, 7, 3), (0, 7, 3), (2, 7, 3), (0, 0, 0), (2, 7, 3), (0, 7, 3), (2, 7, 3), (0, 3, 7)], [(0, 0, 4), (2, 3, 7), (1, 2, 6), (2, 3, 7), (0, 0, 0), (2, 3, 7), (1, 2, 6), (2, 3, 7)], [(2, 7, 3), (0, 2, 0), (2, 7, 3), (0, 3, 7), (2, 7, 3), (0, 0, 0), (2, 7, 3), (0, 3, 7)], [(1, 6, 2), (2, 3, 7), (0, 2, 6), (2, 3, 7), (1, 6, 2), (2, 3, 7), (0, 0, 0), (2, 3, 7)], [(2, 7, 3), (0, 7, 3), (2, 7, 3), (0, 3, 7), (2, 7, 3), (0, 7, 3), (2, 7, 3), (0, 0, 0)]]
def DL3 : List (List ℕ) := [[0, 1, 1, 1, 0, 1, 1, 1], [2, 0, 2, 1, 2, 2, 2, 1], [2, 1, 0, 1, 2, 1, 0, 1], [2, 2, 2, 0, 2, 2, 2, 0], [1, 1, 1, 1, 0, 1, 1, 1], [2, 3, 2, 1, 2, 0, 2, 1], [2, 1, 1, 1, 2, 1, 0, 1], [2, 2, 2, 1, 2, 2, 2, 0]]
def R1L3 : List ℕ := [0, 2, 3]
def R2L3 : List ℕ := [4, 6, 7]
def L3_0 : List (List ℕ × List ℕ) := [([0, 4, 2, 6, 1, 5, 3, 7], [0, 4, 2, 6, 1, 5, 3, 7]), ([1, 4, 2, 6, 0, 5, 3, 7], [4, 0, 2, 6, 1, 5, 3, 7]), ([2, 5, 1, 6, 3, 4, 0, 7], [6, 2, 0, 4, 5, 1, 3, 7]), ([3, 5, 1, 6, 2, 4, 0, 7], [6, 2, 4, 0, 5, 1, 3, 7]), ([4, 2, 6, 1, 5, 3, 7, 0], [7, 3, 1, 5, 0, 4, 2, 6]), ([5, 2, 6, 1, 4, 3, 7, 0], [7, 3, 1, 5, 4, 0, 2, 6]), ([6, 3, 5, 1, 7, 2, 4, 0], [7, 3, 5, 1, 6, 2, 0, 4]), ([7, 3, 5, 1, 6, 2, 4, 0], [7, 3, 5, 1, 6, 2, 4, 0])]
set_option maxHeartbeats 10000000 in
theorem chk3_0 : L3_0.all (fun p => chk 7 Tl3 p.1 p.2) = true := by decide
def L3 : List (List ℕ × List ℕ) := L3_0

set_option maxRecDepth 100000 in
theorem chkall3 : L3.all (fun p => chk 7 Tl3 p.1 p.2) = true := by
  simp only [L3, List.all_append, chk3_0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup3 : (L3.map fun p => code 7 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len3 : L3.length = 2 ^ 3 := by decide

set_option maxHeartbeats 10000000 in
theorem cert3 : CertOK (TF 7 Tl3) (fun y z => (RL3.getD y []).getD z false)
    (fun y z => (F 7 (((PL3.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 7 (((PL3.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 7 (((PL3.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL3.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots3 : ∀ y z : Fin 8, (RL3.getD y []).getD z false = true →
    ∃ i : Fin 3, F 7 R1L3 ⟨i.val % 8, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 7 R2L3 ⟨i.val % 8, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl3 : (∀ k : Fin 8, ((TF 7 Tl3 k ⟨0, by norm_num⟩ : Fin 8) : ℕ) = ((k : ℕ) + 1) % 8) ∧
    (∀ x : Fin 8, x.val + 1 = 8 → ∀ y, TF 7 Tl3 x y = y) ∧
    (∀ x y : Fin 8, ∀ hx : x.val + 1 < 8, ∀ hy : y.val + 1 < 8,
      TF 7 Tl3 x ⟨y.val + 1, hy⟩ = TF 7 Tl3 (TF 7 Tl3 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 7 Tl3 x y) := by decide


theorem final3 (op : Fin (2 ^ 3) → Fin (2 ^ 3) → Fin (2 ^ 3))
    (h1 : ∀ k : Fin (2 ^ 3), ((op k ⟨0, Nat.two_pow_pos 3⟩ : Fin (2 ^ 3)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 3)
    (h2 : ∀ x y z : Fin (2 ^ 3), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 3 op = [1, 2, 4, 8, 64, 128].getD 3 0 := by
  have hop : ∀ x y, op x y = TF 7 Tl3 x y :=
    op_eq_tbl (N := 8) (by norm_num) op (TF 7 Tl3) h1 h2 tbl3.1 tbl3.2.1 tbl3.2.2
  have hop' : op = TF 7 Tl3 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 3 0 = 2 ^ 3 by rfl]
  apply le_antisymm
  · exact card_le (TF 7 Tl3) 3 (fun i => F 7 R1L3 ⟨i.val % 8, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 7 R2L3 ⟨i.val % 8, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert3 roots3
  · have := card_ge 7 Tl3 L3 chkall3 nodup3
    rw [len3] at this
    exact this

def Tl4 : List (List ℕ) := [[1, 11, 13, 15, 1, 11, 13, 15, 1, 11, 13, 15, 1, 11, 13, 15], [2, 11, 14, 15, 2, 11, 14, 15, 2, 11, 14, 15, 2, 11, 14, 15], [3, 7, 11, 15, 3, 7, 11, 15, 3, 7, 11, 15, 3, 7, 11, 15], [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15], [5, 7, 13, 15, 5, 7, 13, 15, 5, 7, 13, 15, 5, 7, 13, 15], [6, 7, 14, 15, 6, 7, 14, 15, 6, 7, 14, 15, 6, 7, 14, 15], [7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15], [8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15], [9, 11, 13, 15, 9, 11, 13, 15, 9, 11, 13, 15, 9, 11, 13, 15], [10, 11, 14, 15, 10, 11, 14, 15, 10, 11, 14, 15, 10, 11, 14, 15], [11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15], [12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15], [13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15], [14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]
def RL4 : List (List Bool) := [[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]]
def PL4 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 0, 8), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15)], [(6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (3, 5, 13), (6, 15, 7), (2, 7, 15), (6, 15, 7), (0, 1, 9), (6, 15, 7), (2, 7, 15), (6, 15, 7), (0, 0, 2), (6, 15, 7), (2, 7, 15)], [(5, 14, 6), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 6, 14), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 2, 10), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 6, 14), (6, 7, 15)], [(6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 7, 15), (6, 15, 7), (2, 15, 7), (6, 15, 7), (2, 0, 2), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 7, 15)], [(3, 12, 4), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 12, 4), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15)], [(6, 15, 7), (3, 13, 5), (6, 15, 7), (2, 7, 15), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (3, 13, 5), (6, 15, 7), (2, 7, 15), (6, 15, 7), (4, 0, 2), (6, 15, 7), (2, 7, 15)], [(5, 14, 6), (6, 7, 15), (3, 14, 6), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 14, 6), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 6, 14), (6, 7, 15)], [(6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 15, 7), (6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 15, 7), (6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 7, 15)], [(0, 0, 8), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15)], [(6, 15, 7), (0, 1, 9), (6, 15, 7), (2, 7, 15), (6, 15, 7), (3, 5, 13), (6, 15, 7), (2, 7, 15), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (8, 0, 2), (6, 15, 7), (2, 7, 15)], [(5, 14, 6), (6, 7, 15), (0, 2, 10), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 6, 14), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 6, 14), (6, 7, 15)], [(6, 15, 7), (2, 15, 7), (6, 15, 7), (2, 2, 0), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 7, 15), (6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 7, 15)], [(3, 12, 4), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 4, 12), (6, 7, 15), (5, 6, 14), (6, 7, 15), (3, 12, 4), (6, 7, 15), (5, 6, 14), (6, 7, 15), (0, 0, 0), (6, 7, 15), (5, 6, 14), (6, 7, 15)], [(6, 15, 7), (0, 2, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (4, 2, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (8, 2, 0), (6, 15, 7), (2, 7, 15), (6, 15, 7), (0, 0, 0), (6, 15, 7), (2, 7, 15)], [(5, 14, 6), (6, 7, 15), (3, 14, 6), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 6, 14), (6, 7, 15), (5, 14, 6), (6, 7, 15), (3, 14, 6), (6, 7, 15), (5, 14, 6), (6, 7, 15), (0, 0, 0), (6, 7, 15)], [(6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 15, 7), (6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 7, 15), (6, 15, 7), (2, 15, 7), (6, 15, 7), (3, 15, 7), (6, 15, 7), (2, 15, 7), (6, 15, 7), (0, 0, 0)]]
def DL4 : List (List ℕ) := [[0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1], [2, 0, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1, 2, 2, 2, 1], [2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1], [2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1], [2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1], [2, 4, 2, 1, 2, 0, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 0, 1], [2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0], [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1], [2, 1, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1, 2, 2, 2, 1], [2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1], [2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 1], [2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1], [2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1], [2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 1], [2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0]]
def R1L4 : List ℕ := [0, 1, 2, 4, 6, 7]
def R2L4 : List ℕ := [8, 9, 10, 12, 14, 15]
def L4_0 : List (List ℕ × List ℕ) := [([0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15], [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([1, 8, 4, 12, 2, 10, 6, 14, 0, 9, 5, 13, 3, 11, 7, 15], [8, 0, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([0, 9, 4, 12, 2, 10, 6, 14, 1, 8, 5, 13, 3, 11, 7, 15], [0, 8, 4, 12, 2, 10, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([1, 9, 4, 12, 2, 10, 6, 14, 0, 8, 5, 13, 3, 11, 7, 15], [8, 0, 4, 12, 2, 10, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([0, 8, 5, 12, 2, 10, 6, 14, 1, 9, 4, 13, 3, 11, 7, 15], [0, 8, 4, 12, 10, 2, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([1, 8, 5, 12, 2, 10, 6, 14, 0, 9, 4, 13, 3, 11, 7, 15], [8, 0, 4, 12, 10, 2, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([0, 9, 5, 12, 2, 10, 6, 14, 1, 8, 4, 13, 3, 11, 7, 15], [0, 8, 4, 12, 10, 2, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([1, 9, 5, 12, 2, 10, 6, 14, 0, 8, 4, 13, 3, 11, 7, 15], [8, 0, 4, 12, 10, 2, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15])]
set_option maxHeartbeats 10000000 in
theorem chk4_0 : L4_0.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_1 : List (List ℕ × List ℕ) := [([2, 8, 4, 12, 1, 10, 6, 14, 3, 9, 5, 13, 0, 11, 7, 15], [12, 4, 0, 8, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([3, 8, 4, 12, 1, 10, 6, 14, 2, 9, 5, 13, 0, 11, 7, 15], [12, 4, 8, 0, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([2, 9, 4, 12, 1, 10, 6, 14, 3, 8, 5, 13, 0, 11, 7, 15], [12, 4, 0, 8, 2, 10, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([3, 9, 4, 12, 1, 10, 6, 14, 2, 8, 5, 13, 0, 11, 7, 15], [12, 4, 8, 0, 2, 10, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([2, 8, 5, 12, 1, 10, 6, 14, 3, 9, 4, 13, 0, 11, 7, 15], [12, 4, 0, 8, 10, 2, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([3, 8, 5, 12, 1, 10, 6, 14, 2, 9, 4, 13, 0, 11, 7, 15], [12, 4, 8, 0, 10, 2, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]), ([2, 9, 5, 12, 1, 10, 6, 14, 3, 8, 4, 13, 0, 11, 7, 15], [12, 4, 0, 8, 10, 2, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15]), ([3, 9, 5, 12, 1, 10, 6, 14, 2, 8, 4, 13, 0, 11, 7, 15], [12, 4, 8, 0, 10, 2, 6, 14, 9, 1, 5, 13, 3, 11, 7, 15])]
set_option maxHeartbeats 10000000 in
theorem chk4_1 : L4_1.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_2 : List (List ℕ × List ℕ) := [([4, 10, 2, 13, 6, 9, 1, 14, 5, 11, 3, 12, 7, 8, 0, 15], [14, 6, 2, 10, 0, 8, 4, 12, 13, 5, 1, 9, 11, 3, 7, 15]), ([5, 10, 2, 13, 6, 9, 1, 14, 4, 11, 3, 12, 7, 8, 0, 15], [14, 6, 2, 10, 8, 0, 4, 12, 13, 5, 1, 9, 11, 3, 7, 15]), ([4, 11, 2, 13, 6, 9, 1, 14, 5, 10, 3, 12, 7, 8, 0, 15], [14, 6, 2, 10, 0, 8, 4, 12, 13, 5, 9, 1, 11, 3, 7, 15]), ([5, 11, 2, 13, 6, 9, 1, 14, 4, 10, 3, 12, 7, 8, 0, 15], [14, 6, 2, 10, 8, 0, 4, 12, 13, 5, 9, 1, 11, 3, 7, 15]), ([4, 10, 3, 13, 6, 9, 1, 14, 5, 11, 2, 12, 7, 8, 0, 15], [14, 6, 10, 2, 0, 8, 4, 12, 13, 5, 1, 9, 11, 3, 7, 15]), ([5, 10, 3, 13, 6, 9, 1, 14, 4, 11, 2, 12, 7, 8, 0, 15], [14, 6, 10, 2, 8, 0, 4, 12, 13, 5, 1, 9, 11, 3, 7, 15]), ([4, 11, 3, 13, 6, 9, 1, 14, 5, 10, 2, 12, 7, 8, 0, 15], [14, 6, 10, 2, 0, 8, 4, 12, 13, 5, 9, 1, 11, 3, 7, 15]), ([5, 11, 3, 13, 6, 9, 1, 14, 4, 10, 2, 12, 7, 8, 0, 15], [14, 6, 10, 2, 8, 0, 4, 12, 13, 5, 9, 1, 11, 3, 7, 15])]
set_option maxHeartbeats 10000000 in
theorem chk4_2 : L4_2.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_3 : List (List ℕ × List ℕ) := [([6, 10, 2, 13, 5, 9, 1, 14, 7, 11, 3, 12, 4, 8, 0, 15], [14, 6, 2, 10, 12, 4, 0, 8, 13, 5, 1, 9, 11, 3, 7, 15]), ([7, 10, 2, 13, 5, 9, 1, 14, 6, 11, 3, 12, 4, 8, 0, 15], [14, 6, 2, 10, 12, 4, 8, 0, 13, 5, 1, 9, 11, 3, 7, 15]), ([6, 11, 2, 13, 5, 9, 1, 14, 7, 10, 3, 12, 4, 8, 0, 15], [14, 6, 2, 10, 12, 4, 0, 8, 13, 5, 9, 1, 11, 3, 7, 15]), ([7, 11, 2, 13, 5, 9, 1, 14, 6, 10, 3, 12, 4, 8, 0, 15], [14, 6, 2, 10, 12, 4, 8, 0, 13, 5, 9, 1, 11, 3, 7, 15]), ([6, 10, 3, 13, 5, 9, 1, 14, 7, 11, 2, 12, 4, 8, 0, 15], [14, 6, 10, 2, 12, 4, 0, 8, 13, 5, 1, 9, 11, 3, 7, 15]), ([7, 10, 3, 13, 5, 9, 1, 14, 6, 11, 2, 12, 4, 8, 0, 15], [14, 6, 10, 2, 12, 4, 8, 0, 13, 5, 1, 9, 11, 3, 7, 15]), ([6, 11, 3, 13, 5, 9, 1, 14, 7, 10, 2, 12, 4, 8, 0, 15], [14, 6, 10, 2, 12, 4, 0, 8, 13, 5, 9, 1, 11, 3, 7, 15]), ([7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0, 15], [14, 6, 10, 2, 12, 4, 8, 0, 13, 5, 9, 1, 11, 3, 7, 15])]
set_option maxHeartbeats 10000000 in
theorem chk4_3 : L4_3.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_4 : List (List ℕ × List ℕ) := [([8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 0, 8, 4, 12, 2, 10, 6, 14]), ([9, 4, 12, 2, 10, 6, 14, 1, 8, 5, 13, 3, 11, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 8, 0, 4, 12, 2, 10, 6, 14]), ([8, 5, 12, 2, 10, 6, 14, 1, 9, 4, 13, 3, 11, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 0, 8, 4, 12, 2, 10, 6, 14]), ([9, 5, 12, 2, 10, 6, 14, 1, 8, 4, 13, 3, 11, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 8, 0, 4, 12, 2, 10, 6, 14]), ([8, 4, 13, 2, 10, 6, 14, 1, 9, 5, 12, 3, 11, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 0, 8, 4, 12, 10, 2, 6, 14]), ([9, 4, 13, 2, 10, 6, 14, 1, 8, 5, 12, 3, 11, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 8, 0, 4, 12, 10, 2, 6, 14]), ([8, 5, 13, 2, 10, 6, 14, 1, 9, 4, 12, 3, 11, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 0, 8, 4, 12, 10, 2, 6, 14]), ([9, 5, 13, 2, 10, 6, 14, 1, 8, 4, 12, 3, 11, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 8, 0, 4, 12, 10, 2, 6, 14])]
set_option maxHeartbeats 10000000 in
theorem chk4_4 : L4_4.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_5 : List (List ℕ × List ℕ) := [([10, 4, 12, 2, 9, 6, 14, 1, 11, 5, 13, 3, 8, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 12, 4, 0, 8, 2, 10, 6, 14]), ([11, 4, 12, 2, 9, 6, 14, 1, 10, 5, 13, 3, 8, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 12, 4, 8, 0, 2, 10, 6, 14]), ([10, 5, 12, 2, 9, 6, 14, 1, 11, 4, 13, 3, 8, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 12, 4, 0, 8, 2, 10, 6, 14]), ([11, 5, 12, 2, 9, 6, 14, 1, 10, 4, 13, 3, 8, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 12, 4, 8, 0, 2, 10, 6, 14]), ([10, 4, 13, 2, 9, 6, 14, 1, 11, 5, 12, 3, 8, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 12, 4, 0, 8, 10, 2, 6, 14]), ([11, 4, 13, 2, 9, 6, 14, 1, 10, 5, 12, 3, 8, 7, 15, 0], [15, 7, 3, 11, 1, 9, 5, 13, 12, 4, 8, 0, 10, 2, 6, 14]), ([10, 5, 13, 2, 9, 6, 14, 1, 11, 4, 12, 3, 8, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 12, 4, 0, 8, 10, 2, 6, 14]), ([11, 5, 13, 2, 9, 6, 14, 1, 10, 4, 12, 3, 8, 7, 15, 0], [15, 7, 3, 11, 9, 1, 5, 13, 12, 4, 8, 0, 10, 2, 6, 14])]
set_option maxHeartbeats 10000000 in
theorem chk4_5 : L4_5.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_6 : List (List ℕ × List ℕ) := [([12, 6, 10, 3, 14, 5, 9, 1, 13, 7, 11, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 2, 10, 0, 8, 4, 12]), ([13, 6, 10, 3, 14, 5, 9, 1, 12, 7, 11, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 2, 10, 8, 0, 4, 12]), ([12, 7, 10, 3, 14, 5, 9, 1, 13, 6, 11, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 2, 10, 0, 8, 4, 12]), ([13, 7, 10, 3, 14, 5, 9, 1, 12, 6, 11, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 2, 10, 8, 0, 4, 12]), ([12, 6, 11, 3, 14, 5, 9, 1, 13, 7, 10, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 10, 2, 0, 8, 4, 12]), ([13, 6, 11, 3, 14, 5, 9, 1, 12, 7, 10, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 10, 2, 8, 0, 4, 12]), ([12, 7, 11, 3, 14, 5, 9, 1, 13, 6, 10, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 0, 8, 4, 12]), ([13, 7, 11, 3, 14, 5, 9, 1, 12, 6, 10, 2, 15, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 8, 0, 4, 12])]
set_option maxHeartbeats 10000000 in
theorem chk4_6 : L4_6.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4_7 : List (List ℕ × List ℕ) := [([14, 6, 10, 3, 13, 5, 9, 1, 15, 7, 11, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 2, 10, 12, 4, 0, 8]), ([15, 6, 10, 3, 13, 5, 9, 1, 14, 7, 11, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 2, 10, 12, 4, 8, 0]), ([14, 7, 10, 3, 13, 5, 9, 1, 15, 6, 11, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 2, 10, 12, 4, 0, 8]), ([15, 7, 10, 3, 13, 5, 9, 1, 14, 6, 11, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 2, 10, 12, 4, 8, 0]), ([14, 6, 11, 3, 13, 5, 9, 1, 15, 7, 10, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 10, 2, 12, 4, 0, 8]), ([15, 6, 11, 3, 13, 5, 9, 1, 14, 7, 10, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 1, 9, 14, 6, 10, 2, 12, 4, 8, 0]), ([14, 7, 11, 3, 13, 5, 9, 1, 15, 6, 10, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 0, 8]), ([15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0], [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0])]
set_option maxHeartbeats 10000000 in
theorem chk4_7 : L4_7.all (fun p => chk 15 Tl4 p.1 p.2) = true := by decide
def L4 : List (List ℕ × List ℕ) := L4_0 ++ L4_1 ++ L4_2 ++ L4_3 ++ L4_4 ++ L4_5 ++ L4_6 ++ L4_7

set_option maxRecDepth 100000 in
theorem chkall4 : L4.all (fun p => chk 15 Tl4 p.1 p.2) = true := by
  simp only [L4, List.all_append, chk4_0, chk4_1, chk4_2, chk4_3, chk4_4, chk4_5, chk4_6, chk4_7, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup4 : (L4.map fun p => code 15 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len4 : L4.length = 2 ^ 6 := by decide

set_option maxHeartbeats 10000000 in
theorem cert4 : CertOK (TF 15 Tl4) (fun y z => (RL4.getD y []).getD z false)
    (fun y z => (F 15 (((PL4.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 15 (((PL4.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 15 (((PL4.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL4.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots4 : ∀ y z : Fin 16, (RL4.getD y []).getD z false = true →
    ∃ i : Fin 6, F 15 R1L4 ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 15 R2L4 ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl4 : (∀ k : Fin 16, ((TF 15 Tl4 k ⟨0, by norm_num⟩ : Fin 16) : ℕ) = ((k : ℕ) + 1) % 16) ∧
    (∀ x : Fin 16, x.val + 1 = 16 → ∀ y, TF 15 Tl4 x y = y) ∧
    (∀ x y : Fin 16, ∀ hx : x.val + 1 < 16, ∀ hy : y.val + 1 < 16,
      TF 15 Tl4 x ⟨y.val + 1, hy⟩ = TF 15 Tl4 (TF 15 Tl4 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 15 Tl4 x y) := by decide


theorem final4 (op : Fin (2 ^ 4) → Fin (2 ^ 4) → Fin (2 ^ 4))
    (h1 : ∀ k : Fin (2 ^ 4), ((op k ⟨0, Nat.two_pow_pos 4⟩ : Fin (2 ^ 4)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 4)
    (h2 : ∀ x y z : Fin (2 ^ 4), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 4 op = [1, 2, 4, 8, 64, 128].getD 4 0 := by
  have hop : ∀ x y, op x y = TF 15 Tl4 x y :=
    op_eq_tbl (N := 16) (by norm_num) op (TF 15 Tl4) h1 h2 tbl4.1 tbl4.2.1 tbl4.2.2
  have hop' : op = TF 15 Tl4 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 4 0 = 2 ^ 6 by rfl]
  apply le_antisymm
  · exact card_le (TF 15 Tl4) 6 (fun i => F 15 R1L4 ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 15 R2L4 ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert4 roots4
  · have := card_ge 15 Tl4 L4 chkall4 nodup4
    rw [len4] at this
    exact this

def Tl5 : List (List ℕ) := [[1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31], [2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31], [3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31], [5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31], [6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31], [7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31], [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31], [9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31], [10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31], [11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31], [12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31], [13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31], [14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31], [15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31], [18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31], [19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31], [20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31], [21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31], [22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31], [23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31], [24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31], [25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31], [26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31], [27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31], [28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31], [29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31], [30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]
def RL5 : List (List Bool) := [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]]
def PL5 : List (List (ℕ × ℕ × ℕ)) := [[(0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 16), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (0, 0, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 2), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 8, 12), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 6), (22, 31, 23), (4, 23, 31)], [(21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (1, 8, 12), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 0, 2), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 8, 12), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 0, 6), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31)], [(19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 0, 8), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 13, 29), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 1, 9), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (4, 0, 2), (22, 31, 23), (2, 23, 31)], [(21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 2, 10), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (6, 0, 2), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 23, 31)], [(7, 24, 8), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 24, 8), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (7, 25, 9), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 25, 9), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (8, 0, 2), (22, 31, 23), (4, 23, 31)], [(21, 30, 22), (22, 23, 31), (7, 26, 10), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 26, 10), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 2, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 2, 4), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 10, 14), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 23, 31)], [(19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (0, 2, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 29, 13), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (2, 23, 31), (22, 31, 23), (0, 2, 4), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 29, 13), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 10, 14), (22, 31, 23), (2, 23, 31)], [(21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 31, 23), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 31, 23), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (3, 23, 31)], [(0, 0, 16), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (0, 12, 8), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 4, 2), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (16, 0, 2), (22, 31, 23), (4, 23, 31)], [(21, 30, 22), (22, 23, 31), (1, 12, 8), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 12, 8), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 4, 2), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (18, 0, 2), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31)], [(19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 8, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 9, 1), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (3, 13, 29), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (2, 23, 31), (22, 31, 23), (11, 29, 13), (22, 31, 23), (4, 23, 31), (22, 31, 23), (20, 0, 2), (22, 31, 23), (2, 23, 31)], [(21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 10, 2), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (6, 2, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 23, 31)], [(7, 24, 8), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 8, 24), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (7, 24, 8), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (7, 25, 9), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 9, 25), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (7, 25, 9), (22, 31, 23), (4, 23, 31), (22, 31, 23), (11, 13, 29), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (24, 0, 2), (22, 31, 23), (4, 23, 31)], [(21, 30, 22), (22, 23, 31), (7, 26, 10), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 10, 26), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (7, 26, 10), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 22, 30), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 6, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (2, 14, 10), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (18, 2, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (0, 0, 0), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 23, 31)], [(19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (15, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (19, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 20, 28), (22, 23, 31), (21, 22, 30), (22, 23, 31), (3, 28, 20), (22, 23, 31), (21, 22, 30), (22, 23, 31), (0, 0, 0), (22, 23, 31), (21, 22, 30), (22, 23, 31)], [(22, 31, 23), (0, 6, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (4, 2, 0), (22, 31, 23), (2, 23, 31), (22, 31, 23), (8, 2, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 14, 10), (22, 31, 23), (2, 23, 31), (22, 31, 23), (16, 2, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (20, 2, 0), (22, 31, 23), (2, 23, 31), (22, 31, 23), (24, 2, 0), (22, 31, 23), (4, 23, 31), (22, 31, 23), (0, 0, 0), (22, 31, 23), (2, 23, 31)], [(21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (15, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (19, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 22, 30), (6, 23, 31), (21, 30, 22), (22, 23, 31), (3, 30, 22), (6, 23, 31), (21, 30, 22), (22, 23, 31), (0, 0, 0), (6, 23, 31)], [(22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (15, 31, 23), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (3, 31, 23), (22, 31, 23), (4, 31, 23), (6, 31, 23), (19, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 23, 31), (22, 31, 23), (4, 31, 23), (6, 31, 23), (3, 31, 23), (22, 31, 23), (2, 31, 23), (6, 31, 23), (0, 0, 0)]]
def DL5 : List (List ℕ) := [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 0, 2, 1, 2, 3, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 3, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1], [2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1], [2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1], [2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], [2, 4, 2, 1, 2, 0, 2, 1, 2, 4, 2, 1, 2, 3, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1, 2, 3, 2, 1, 2, 2, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1], [2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1], [2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], [2, 3, 2, 1, 2, 4, 2, 1, 2, 4, 2, 1, 2, 0, 2, 1, 2, 3, 2, 1, 2, 4, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 2, 1, 2, 3, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 0, 2, 1, 2, 3, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1], [2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1], [2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1], [2, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1], [2, 4, 2, 1, 2, 3, 2, 1, 2, 4, 2, 1, 2, 3, 2, 1, 2, 4, 2, 1, 2, 0, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 0, 1], [2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 2, 3, 2, 1, 2, 1, 2, 1, 2, 3, 2, 1, 2, 2, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1, 2, 2, 2, 1], [2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1], [2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 1], [2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1], [2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 0, 2, 1], [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0]]
def R1L5 : List ℕ := [0, 8, 9, 10, 20, 22, 23]
def R2L5 : List ℕ := [16, 24, 25, 26, 28, 30, 31]
def L5_0 : List (List ℕ × List ℕ) := [([0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31], [0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([1, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 0, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31], [16, 0, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([2, 16, 8, 24, 5, 20, 12, 28, 1, 18, 10, 26, 6, 22, 14, 30, 3, 17, 9, 25, 4, 21, 13, 29, 0, 19, 11, 27, 7, 23, 15, 31], [24, 8, 0, 16, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([3, 16, 8, 24, 5, 20, 12, 28, 1, 18, 10, 26, 6, 22, 14, 30, 2, 17, 9, 25, 4, 21, 13, 29, 0, 19, 11, 27, 7, 23, 15, 31], [24, 8, 16, 0, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([0, 18, 8, 24, 4, 21, 12, 28, 2, 17, 10, 26, 6, 22, 14, 30, 1, 19, 9, 25, 5, 20, 13, 29, 3, 16, 11, 27, 7, 23, 15, 31], [0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([1, 18, 8, 24, 4, 21, 12, 28, 2, 17, 10, 26, 6, 22, 14, 30, 0, 19, 9, 25, 5, 20, 13, 29, 3, 16, 11, 27, 7, 23, 15, 31], [16, 0, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([2, 18, 8, 24, 5, 21, 12, 28, 1, 17, 10, 26, 6, 22, 14, 30, 3, 19, 9, 25, 4, 20, 13, 29, 0, 16, 11, 27, 7, 23, 15, 31], [24, 8, 0, 16, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([3, 18, 8, 24, 5, 21, 12, 28, 1, 17, 10, 26, 6, 22, 14, 30, 2, 19, 9, 25, 4, 20, 13, 29, 0, 16, 11, 27, 7, 23, 15, 31], [24, 8, 16, 0, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_0 : L5_0.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_1 : List (List ℕ × List ℕ) := [([0, 16, 10, 24, 4, 20, 13, 28, 2, 18, 9, 26, 6, 22, 14, 30, 1, 17, 11, 25, 5, 21, 12, 29, 3, 19, 8, 27, 7, 23, 15, 31], [0, 16, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([1, 16, 10, 24, 4, 20, 13, 28, 2, 18, 9, 26, 6, 22, 14, 30, 0, 17, 11, 25, 5, 21, 12, 29, 3, 19, 8, 27, 7, 23, 15, 31], [16, 0, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([2, 16, 10, 24, 5, 20, 13, 28, 1, 18, 9, 26, 6, 22, 14, 30, 3, 17, 11, 25, 4, 21, 12, 29, 0, 19, 8, 27, 7, 23, 15, 31], [24, 8, 0, 16, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([3, 16, 10, 24, 5, 20, 13, 28, 1, 18, 9, 26, 6, 22, 14, 30, 2, 17, 11, 25, 4, 21, 12, 29, 0, 19, 8, 27, 7, 23, 15, 31], [24, 8, 16, 0, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([0, 18, 10, 24, 4, 21, 13, 28, 2, 17, 9, 26, 6, 22, 14, 30, 1, 19, 11, 25, 5, 20, 12, 29, 3, 16, 8, 27, 7, 23, 15, 31], [0, 16, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([1, 18, 10, 24, 4, 21, 13, 28, 2, 17, 9, 26, 6, 22, 14, 30, 0, 19, 11, 25, 5, 20, 12, 29, 3, 16, 8, 27, 7, 23, 15, 31], [16, 0, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([2, 18, 10, 24, 5, 21, 13, 28, 1, 17, 9, 26, 6, 22, 14, 30, 3, 19, 11, 25, 4, 20, 12, 29, 0, 16, 8, 27, 7, 23, 15, 31], [24, 8, 0, 16, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]), ([3, 18, 10, 24, 5, 21, 13, 28, 1, 17, 9, 26, 6, 22, 14, 30, 2, 19, 11, 25, 4, 20, 12, 29, 0, 16, 8, 27, 7, 23, 15, 31], [24, 8, 16, 0, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30, 25, 9, 1, 17, 21, 5, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_1 : L5_1.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_2 : List (List ℕ × List ℕ) := [([4, 17, 9, 25, 2, 20, 12, 28, 6, 18, 10, 26, 1, 22, 14, 30, 5, 16, 8, 24, 3, 21, 13, 29, 7, 19, 11, 27, 0, 23, 15, 31], [28, 12, 4, 20, 0, 16, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([5, 17, 9, 25, 2, 20, 12, 28, 6, 18, 10, 26, 1, 22, 14, 30, 4, 16, 8, 24, 3, 21, 13, 29, 7, 19, 11, 27, 0, 23, 15, 31], [28, 12, 4, 20, 16, 0, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([6, 17, 9, 25, 3, 20, 12, 28, 5, 18, 10, 26, 1, 22, 14, 30, 7, 16, 8, 24, 2, 21, 13, 29, 4, 19, 11, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 0, 16, 18, 2, 10, 26, 6, 22, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([7, 17, 9, 25, 3, 20, 12, 28, 5, 18, 10, 26, 1, 22, 14, 30, 6, 16, 8, 24, 2, 21, 13, 29, 4, 19, 11, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 16, 0, 18, 2, 10, 26, 6, 22, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([4, 19, 9, 25, 2, 21, 12, 28, 6, 17, 10, 26, 1, 22, 14, 30, 5, 18, 8, 24, 3, 20, 13, 29, 7, 16, 11, 27, 0, 23, 15, 31], [28, 12, 4, 20, 0, 16, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([5, 19, 9, 25, 2, 21, 12, 28, 6, 17, 10, 26, 1, 22, 14, 30, 4, 18, 8, 24, 3, 20, 13, 29, 7, 16, 11, 27, 0, 23, 15, 31], [28, 12, 4, 20, 16, 0, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([6, 19, 9, 25, 3, 21, 12, 28, 5, 17, 10, 26, 1, 22, 14, 30, 7, 18, 8, 24, 2, 20, 13, 29, 4, 16, 11, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 0, 16, 18, 2, 10, 26, 6, 22, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([7, 19, 9, 25, 3, 21, 12, 28, 5, 17, 10, 26, 1, 22, 14, 30, 6, 18, 8, 24, 2, 20, 13, 29, 4, 16, 11, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 16, 0, 18, 2, 10, 26, 6, 22, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_2 : L5_2.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_3 : List (List ℕ × List ℕ) := [([4, 17, 11, 25, 2, 20, 13, 28, 6, 18, 9, 26, 1, 22, 14, 30, 5, 16, 10, 24, 3, 21, 12, 29, 7, 19, 8, 27, 0, 23, 15, 31], [28, 12, 4, 20, 0, 16, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([5, 17, 11, 25, 2, 20, 13, 28, 6, 18, 9, 26, 1, 22, 14, 30, 4, 16, 10, 24, 3, 21, 12, 29, 7, 19, 8, 27, 0, 23, 15, 31], [28, 12, 4, 20, 16, 0, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([6, 17, 11, 25, 3, 20, 13, 28, 5, 18, 9, 26, 1, 22, 14, 30, 7, 16, 10, 24, 2, 21, 12, 29, 4, 19, 8, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 0, 16, 26, 10, 18, 2, 22, 6, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([7, 17, 11, 25, 3, 20, 13, 28, 5, 18, 9, 26, 1, 22, 14, 30, 6, 16, 10, 24, 2, 21, 12, 29, 4, 19, 8, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 16, 0, 26, 10, 18, 2, 22, 6, 14, 30, 17, 1, 9, 25, 5, 21, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([4, 19, 11, 25, 2, 21, 13, 28, 6, 17, 9, 26, 1, 22, 14, 30, 5, 18, 10, 24, 3, 20, 12, 29, 7, 16, 8, 27, 0, 23, 15, 31], [28, 12, 4, 20, 0, 16, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([5, 19, 11, 25, 2, 21, 13, 28, 6, 17, 9, 26, 1, 22, 14, 30, 4, 18, 10, 24, 3, 20, 12, 29, 7, 16, 8, 27, 0, 23, 15, 31], [28, 12, 4, 20, 16, 0, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([6, 19, 11, 25, 3, 21, 13, 28, 5, 17, 9, 26, 1, 22, 14, 30, 7, 18, 10, 24, 2, 20, 12, 29, 4, 16, 8, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 0, 16, 26, 10, 18, 2, 22, 6, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31]), ([7, 19, 11, 25, 3, 21, 13, 28, 5, 17, 9, 26, 1, 22, 14, 30, 6, 18, 10, 24, 2, 20, 12, 29, 4, 16, 8, 27, 0, 23, 15, 31], [28, 12, 20, 4, 24, 8, 16, 0, 26, 10, 18, 2, 22, 6, 14, 30, 25, 9, 17, 1, 21, 5, 13, 29, 19, 3, 11, 27, 7, 23, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_3 : L5_3.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_4 : List (List ℕ × List ℕ) := [([8, 20, 4, 26, 12, 18, 2, 29, 10, 22, 6, 25, 14, 17, 1, 30, 9, 21, 5, 27, 13, 19, 3, 28, 11, 23, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 0, 16, 8, 24, 4, 20, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([9, 20, 4, 26, 12, 18, 2, 29, 10, 22, 6, 25, 14, 17, 1, 30, 8, 21, 5, 27, 13, 19, 3, 28, 11, 23, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 16, 0, 8, 24, 4, 20, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([10, 20, 4, 26, 13, 18, 2, 29, 9, 22, 6, 25, 14, 17, 1, 30, 11, 21, 5, 27, 12, 19, 3, 28, 8, 23, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 0, 16, 20, 4, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([11, 20, 4, 26, 13, 18, 2, 29, 9, 22, 6, 25, 14, 17, 1, 30, 10, 21, 5, 27, 12, 19, 3, 28, 8, 23, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 16, 0, 20, 4, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([8, 22, 4, 26, 12, 19, 2, 29, 10, 21, 6, 25, 14, 17, 1, 30, 9, 23, 5, 27, 13, 18, 3, 28, 11, 20, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 0, 16, 8, 24, 4, 20, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([9, 22, 4, 26, 12, 19, 2, 29, 10, 21, 6, 25, 14, 17, 1, 30, 8, 23, 5, 27, 13, 18, 3, 28, 11, 20, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 16, 0, 8, 24, 4, 20, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([10, 22, 4, 26, 13, 19, 2, 29, 9, 21, 6, 25, 14, 17, 1, 30, 11, 23, 5, 27, 12, 18, 3, 28, 8, 20, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 0, 16, 20, 4, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([11, 22, 4, 26, 13, 19, 2, 29, 9, 21, 6, 25, 14, 17, 1, 30, 10, 23, 5, 27, 12, 18, 3, 28, 8, 20, 7, 24, 15, 16, 0, 31], [30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 16, 0, 20, 4, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_4 : L5_4.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_5 : List (List ℕ × List ℕ) := [([8, 20, 6, 26, 12, 18, 3, 29, 10, 22, 5, 25, 14, 17, 1, 30, 9, 21, 7, 27, 13, 19, 2, 28, 11, 23, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 0, 16, 8, 24, 4, 20, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([9, 20, 6, 26, 12, 18, 3, 29, 10, 22, 5, 25, 14, 17, 1, 30, 8, 21, 7, 27, 13, 19, 2, 28, 11, 23, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 16, 0, 8, 24, 4, 20, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([10, 20, 6, 26, 13, 18, 3, 29, 9, 22, 5, 25, 14, 17, 1, 30, 11, 21, 7, 27, 12, 19, 2, 28, 8, 23, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 0, 16, 20, 4, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([11, 20, 6, 26, 13, 18, 3, 29, 9, 22, 5, 25, 14, 17, 1, 30, 10, 21, 7, 27, 12, 19, 2, 28, 8, 23, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 16, 0, 20, 4, 12, 28, 29, 13, 5, 21, 1, 17, 9, 25, 27, 11, 3, 19, 23, 7, 15, 31]), ([8, 22, 6, 26, 12, 19, 3, 29, 10, 21, 5, 25, 14, 17, 1, 30, 9, 23, 7, 27, 13, 18, 2, 28, 11, 20, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 0, 16, 8, 24, 4, 20, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([9, 22, 6, 26, 12, 19, 3, 29, 10, 21, 5, 25, 14, 17, 1, 30, 8, 23, 7, 27, 13, 18, 2, 28, 11, 20, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 16, 0, 8, 24, 4, 20, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([10, 22, 6, 26, 13, 19, 3, 29, 9, 21, 5, 25, 14, 17, 1, 30, 11, 23, 7, 27, 12, 18, 2, 28, 8, 20, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 0, 16, 20, 4, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31]), ([11, 22, 6, 26, 13, 19, 3, 29, 9, 21, 5, 25, 14, 17, 1, 30, 10, 23, 7, 27, 12, 18, 2, 28, 8, 20, 4, 24, 15, 16, 0, 31], [30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 16, 0, 20, 4, 12, 28, 29, 13, 21, 5, 25, 9, 1, 17, 27, 11, 3, 19, 23, 7, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_5 : L5_5.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_6 : List (List ℕ × List ℕ) := [([12, 21, 5, 27, 10, 18, 2, 29, 14, 22, 6, 25, 9, 17, 1, 30, 13, 20, 4, 26, 11, 19, 3, 28, 15, 23, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 0, 16, 8, 24, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([13, 21, 5, 27, 10, 18, 2, 29, 14, 22, 6, 25, 9, 17, 1, 30, 12, 20, 4, 26, 11, 19, 3, 28, 15, 23, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 16, 0, 8, 24, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([14, 21, 5, 27, 11, 18, 2, 29, 13, 22, 6, 25, 9, 17, 1, 30, 15, 20, 4, 26, 10, 19, 3, 28, 12, 23, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 0, 16, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([15, 21, 5, 27, 11, 18, 2, 29, 13, 22, 6, 25, 9, 17, 1, 30, 14, 20, 4, 26, 10, 19, 3, 28, 12, 23, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 16, 0, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([12, 23, 5, 27, 10, 19, 2, 29, 14, 21, 6, 25, 9, 17, 1, 30, 13, 22, 4, 26, 11, 18, 3, 28, 15, 20, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 0, 16, 8, 24, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([13, 23, 5, 27, 10, 19, 2, 29, 14, 21, 6, 25, 9, 17, 1, 30, 12, 22, 4, 26, 11, 18, 3, 28, 15, 20, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 16, 0, 8, 24, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([14, 23, 5, 27, 11, 19, 2, 29, 13, 21, 6, 25, 9, 17, 1, 30, 15, 22, 4, 26, 10, 18, 3, 28, 12, 20, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 0, 16, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([15, 23, 5, 27, 11, 19, 2, 29, 13, 21, 6, 25, 9, 17, 1, 30, 14, 22, 4, 26, 10, 18, 3, 28, 12, 20, 7, 24, 8, 16, 0, 31], [30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 16, 0, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_6 : L5_6.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_7 : List (List ℕ × List ℕ) := [([12, 21, 7, 27, 10, 18, 3, 29, 14, 22, 5, 25, 9, 17, 1, 30, 13, 20, 6, 26, 11, 19, 2, 28, 15, 23, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 0, 16, 8, 24, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([13, 21, 7, 27, 10, 18, 3, 29, 14, 22, 5, 25, 9, 17, 1, 30, 12, 20, 6, 26, 11, 19, 2, 28, 15, 23, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 16, 0, 8, 24, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([14, 21, 7, 27, 11, 18, 3, 29, 13, 22, 5, 25, 9, 17, 1, 30, 15, 20, 6, 26, 10, 19, 2, 28, 12, 23, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 0, 16, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([15, 21, 7, 27, 11, 18, 3, 29, 13, 22, 5, 25, 9, 17, 1, 30, 14, 20, 6, 26, 10, 19, 2, 28, 12, 23, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0, 29, 13, 5, 21, 17, 1, 9, 25, 27, 11, 19, 3, 23, 7, 15, 31]), ([12, 23, 7, 27, 10, 19, 3, 29, 14, 21, 5, 25, 9, 17, 1, 30, 13, 22, 6, 26, 11, 18, 2, 28, 15, 20, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 0, 16, 8, 24, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([13, 23, 7, 27, 10, 19, 3, 29, 14, 21, 5, 25, 9, 17, 1, 30, 12, 22, 6, 26, 11, 18, 2, 28, 15, 20, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 16, 0, 8, 24, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([14, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 15, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 0, 16, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31]), ([15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0, 31], [30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0, 29, 13, 21, 5, 25, 9, 17, 1, 27, 11, 19, 3, 23, 7, 15, 31])]
set_option maxHeartbeats 10000000 in
theorem chk5_7 : L5_7.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_8 : List (List ℕ × List ℕ) := [([16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([17, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30, 1, 16, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 16, 0, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([18, 8, 24, 4, 21, 12, 28, 2, 17, 10, 26, 6, 22, 14, 30, 1, 19, 9, 25, 5, 20, 13, 29, 3, 16, 11, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 24, 8, 0, 16, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([19, 8, 24, 4, 21, 12, 28, 2, 17, 10, 26, 6, 22, 14, 30, 1, 18, 9, 25, 5, 20, 13, 29, 3, 16, 11, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 24, 8, 16, 0, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([16, 10, 24, 4, 20, 13, 28, 2, 18, 9, 26, 6, 22, 14, 30, 1, 17, 11, 25, 5, 21, 12, 29, 3, 19, 8, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([17, 10, 24, 4, 20, 13, 28, 2, 18, 9, 26, 6, 22, 14, 30, 1, 16, 11, 25, 5, 21, 12, 29, 3, 19, 8, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 16, 0, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([18, 10, 24, 4, 21, 13, 28, 2, 17, 9, 26, 6, 22, 14, 30, 1, 19, 11, 25, 5, 20, 12, 29, 3, 16, 8, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 24, 8, 0, 16, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]), ([19, 10, 24, 4, 21, 13, 28, 2, 17, 9, 26, 6, 22, 14, 30, 1, 18, 11, 25, 5, 20, 12, 29, 3, 16, 8, 27, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 24, 8, 16, 0, 20, 4, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30])]
set_option maxHeartbeats 10000000 in
theorem chk5_8 : L5_8.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_9 : List (List ℕ × List ℕ) := [([16, 8, 26, 4, 20, 12, 29, 2, 18, 10, 25, 6, 22, 14, 30, 1, 17, 9, 27, 5, 21, 13, 28, 3, 19, 11, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 0, 16, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([17, 8, 26, 4, 20, 12, 29, 2, 18, 10, 25, 6, 22, 14, 30, 1, 16, 9, 27, 5, 21, 13, 28, 3, 19, 11, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 16, 0, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([18, 8, 26, 4, 21, 12, 29, 2, 17, 10, 25, 6, 22, 14, 30, 1, 19, 9, 27, 5, 20, 13, 28, 3, 16, 11, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 24, 8, 0, 16, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([19, 8, 26, 4, 21, 12, 29, 2, 17, 10, 25, 6, 22, 14, 30, 1, 18, 9, 27, 5, 20, 13, 28, 3, 16, 11, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 1, 17, 9, 25, 5, 21, 13, 29, 24, 8, 16, 0, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([16, 10, 26, 4, 20, 13, 29, 2, 18, 9, 25, 6, 22, 14, 30, 1, 17, 11, 27, 5, 21, 12, 28, 3, 19, 8, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 0, 16, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([17, 10, 26, 4, 20, 13, 29, 2, 18, 9, 25, 6, 22, 14, 30, 1, 16, 11, 27, 5, 21, 12, 28, 3, 19, 8, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 16, 0, 8, 24, 4, 20, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([18, 10, 26, 4, 21, 13, 29, 2, 17, 9, 25, 6, 22, 14, 30, 1, 19, 11, 27, 5, 20, 12, 28, 3, 16, 8, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 24, 8, 0, 16, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30]), ([19, 10, 26, 4, 21, 13, 29, 2, 17, 9, 25, 6, 22, 14, 30, 1, 18, 11, 27, 5, 20, 12, 28, 3, 16, 8, 24, 7, 23, 15, 31, 0], [31, 15, 7, 23, 3, 19, 11, 27, 25, 9, 1, 17, 21, 5, 13, 29, 24, 8, 16, 0, 20, 4, 12, 28, 26, 10, 2, 18, 22, 6, 14, 30])]
set_option maxHeartbeats 10000000 in
theorem chk5_9 : L5_9.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_10 : List (List ℕ × List ℕ) := [([20, 9, 25, 5, 18, 12, 28, 2, 22, 10, 26, 6, 17, 14, 30, 1, 21, 8, 24, 4, 19, 13, 29, 3, 23, 11, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 4, 20, 0, 16, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30]), ([21, 9, 25, 5, 18, 12, 28, 2, 22, 10, 26, 6, 17, 14, 30, 1, 20, 8, 24, 4, 19, 13, 29, 3, 23, 11, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 4, 20, 16, 0, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30]), ([22, 9, 25, 5, 19, 12, 28, 2, 21, 10, 26, 6, 17, 14, 30, 1, 23, 8, 24, 4, 18, 13, 29, 3, 20, 11, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 20, 4, 24, 8, 0, 16, 18, 2, 10, 26, 6, 22, 14, 30]), ([23, 9, 25, 5, 19, 12, 28, 2, 21, 10, 26, 6, 17, 14, 30, 1, 22, 8, 24, 4, 18, 13, 29, 3, 20, 11, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 20, 4, 24, 8, 16, 0, 18, 2, 10, 26, 6, 22, 14, 30]), ([20, 11, 25, 5, 18, 13, 28, 2, 22, 9, 26, 6, 17, 14, 30, 1, 21, 10, 24, 4, 19, 12, 29, 3, 23, 8, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 4, 20, 0, 16, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30]), ([21, 11, 25, 5, 18, 13, 28, 2, 22, 9, 26, 6, 17, 14, 30, 1, 20, 10, 24, 4, 19, 12, 29, 3, 23, 8, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 4, 20, 16, 0, 8, 24, 18, 2, 10, 26, 6, 22, 14, 30]), ([22, 11, 25, 5, 19, 13, 28, 2, 21, 9, 26, 6, 17, 14, 30, 1, 23, 10, 24, 4, 18, 12, 29, 3, 20, 8, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 20, 4, 24, 8, 0, 16, 18, 2, 10, 26, 6, 22, 14, 30]), ([23, 11, 25, 5, 19, 13, 28, 2, 21, 9, 26, 6, 17, 14, 30, 1, 22, 10, 24, 4, 18, 12, 29, 3, 20, 8, 27, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 20, 4, 24, 8, 16, 0, 18, 2, 10, 26, 6, 22, 14, 30])]
set_option maxHeartbeats 10000000 in
theorem chk5_10 : L5_10.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_11 : List (List ℕ × List ℕ) := [([20, 9, 27, 5, 18, 12, 29, 2, 22, 10, 25, 6, 17, 14, 30, 1, 21, 8, 26, 4, 19, 13, 28, 3, 23, 11, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 4, 20, 0, 16, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30]), ([21, 9, 27, 5, 18, 12, 29, 2, 22, 10, 25, 6, 17, 14, 30, 1, 20, 8, 26, 4, 19, 13, 28, 3, 23, 11, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 4, 20, 16, 0, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30]), ([22, 9, 27, 5, 19, 12, 29, 2, 21, 10, 25, 6, 17, 14, 30, 1, 23, 8, 26, 4, 18, 13, 28, 3, 20, 11, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 20, 4, 24, 8, 0, 16, 26, 10, 18, 2, 22, 6, 14, 30]), ([23, 9, 27, 5, 19, 12, 29, 2, 21, 10, 25, 6, 17, 14, 30, 1, 22, 8, 26, 4, 18, 13, 28, 3, 20, 11, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 17, 1, 9, 25, 5, 21, 13, 29, 28, 12, 20, 4, 24, 8, 16, 0, 26, 10, 18, 2, 22, 6, 14, 30]), ([20, 11, 27, 5, 18, 13, 29, 2, 22, 9, 25, 6, 17, 14, 30, 1, 21, 10, 26, 4, 19, 12, 28, 3, 23, 8, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 4, 20, 0, 16, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30]), ([21, 11, 27, 5, 18, 13, 29, 2, 22, 9, 25, 6, 17, 14, 30, 1, 20, 10, 26, 4, 19, 12, 28, 3, 23, 8, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 4, 20, 16, 0, 8, 24, 26, 10, 18, 2, 22, 6, 14, 30]), ([22, 11, 27, 5, 19, 13, 29, 2, 21, 9, 25, 6, 17, 14, 30, 1, 23, 10, 26, 4, 18, 12, 28, 3, 20, 8, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 20, 4, 24, 8, 0, 16, 26, 10, 18, 2, 22, 6, 14, 30]), ([23, 11, 27, 5, 19, 13, 29, 2, 21, 9, 25, 6, 17, 14, 30, 1, 22, 10, 26, 4, 18, 12, 28, 3, 20, 8, 24, 7, 16, 15, 31, 0], [31, 15, 7, 23, 19, 3, 11, 27, 25, 9, 17, 1, 21, 5, 13, 29, 28, 12, 20, 4, 24, 8, 16, 0, 26, 10, 18, 2, 22, 6, 14, 30])]
set_option maxHeartbeats 10000000 in
theorem chk5_11 : L5_11.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_12 : List (List ℕ × List ℕ) := [([24, 12, 20, 6, 28, 10, 18, 3, 26, 14, 22, 5, 30, 9, 17, 1, 25, 13, 21, 7, 29, 11, 19, 2, 27, 15, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 6, 22, 2, 18, 10, 26, 0, 16, 8, 24, 4, 20, 12, 28]), ([25, 12, 20, 6, 28, 10, 18, 3, 26, 14, 22, 5, 30, 9, 17, 1, 24, 13, 21, 7, 29, 11, 19, 2, 27, 15, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 6, 22, 2, 18, 10, 26, 16, 0, 8, 24, 4, 20, 12, 28]), ([26, 12, 20, 6, 29, 10, 18, 3, 25, 14, 22, 5, 30, 9, 17, 1, 27, 13, 21, 7, 28, 11, 19, 2, 24, 15, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 0, 16, 20, 4, 12, 28]), ([27, 12, 20, 6, 29, 10, 18, 3, 25, 14, 22, 5, 30, 9, 17, 1, 26, 13, 21, 7, 28, 11, 19, 2, 24, 15, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 16, 0, 20, 4, 12, 28]), ([24, 14, 20, 6, 28, 11, 18, 3, 26, 13, 22, 5, 30, 9, 17, 1, 25, 15, 21, 7, 29, 10, 19, 2, 27, 12, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 6, 22, 2, 18, 10, 26, 0, 16, 8, 24, 4, 20, 12, 28]), ([25, 14, 20, 6, 28, 11, 18, 3, 26, 13, 22, 5, 30, 9, 17, 1, 24, 15, 21, 7, 29, 10, 19, 2, 27, 12, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 6, 22, 2, 18, 10, 26, 16, 0, 8, 24, 4, 20, 12, 28]), ([26, 14, 20, 6, 29, 11, 18, 3, 25, 13, 22, 5, 30, 9, 17, 1, 27, 15, 21, 7, 28, 10, 19, 2, 24, 12, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 0, 16, 20, 4, 12, 28]), ([27, 14, 20, 6, 29, 11, 18, 3, 25, 13, 22, 5, 30, 9, 17, 1, 26, 15, 21, 7, 28, 10, 19, 2, 24, 12, 23, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 6, 22, 2, 18, 10, 26, 24, 8, 16, 0, 20, 4, 12, 28])]
set_option maxHeartbeats 10000000 in
theorem chk5_12 : L5_12.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_13 : List (List ℕ × List ℕ) := [([24, 12, 22, 6, 28, 10, 19, 3, 26, 14, 21, 5, 30, 9, 17, 1, 25, 13, 23, 7, 29, 11, 18, 2, 27, 15, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 22, 6, 26, 10, 2, 18, 0, 16, 8, 24, 4, 20, 12, 28]), ([25, 12, 22, 6, 28, 10, 19, 3, 26, 14, 21, 5, 30, 9, 17, 1, 24, 13, 23, 7, 29, 11, 18, 2, 27, 15, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 22, 6, 26, 10, 2, 18, 16, 0, 8, 24, 4, 20, 12, 28]), ([26, 12, 22, 6, 29, 10, 19, 3, 25, 14, 21, 5, 30, 9, 17, 1, 27, 13, 23, 7, 28, 11, 18, 2, 24, 15, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 0, 16, 20, 4, 12, 28]), ([27, 12, 22, 6, 29, 10, 19, 3, 25, 14, 21, 5, 30, 9, 17, 1, 26, 13, 23, 7, 28, 11, 18, 2, 24, 15, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 5, 21, 1, 17, 9, 25, 30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 16, 0, 20, 4, 12, 28]), ([24, 14, 22, 6, 28, 11, 19, 3, 26, 13, 21, 5, 30, 9, 17, 1, 25, 15, 23, 7, 29, 10, 18, 2, 27, 12, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 22, 6, 26, 10, 2, 18, 0, 16, 8, 24, 4, 20, 12, 28]), ([25, 14, 22, 6, 28, 11, 19, 3, 26, 13, 21, 5, 30, 9, 17, 1, 24, 15, 23, 7, 29, 10, 18, 2, 27, 12, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 22, 6, 26, 10, 2, 18, 16, 0, 8, 24, 4, 20, 12, 28]), ([26, 14, 22, 6, 29, 11, 19, 3, 25, 13, 21, 5, 30, 9, 17, 1, 27, 15, 23, 7, 28, 10, 18, 2, 24, 12, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 0, 16, 20, 4, 12, 28]), ([27, 14, 22, 6, 29, 11, 19, 3, 25, 13, 21, 5, 30, 9, 17, 1, 26, 15, 23, 7, 28, 10, 18, 2, 24, 12, 20, 4, 31, 8, 16, 0], [31, 15, 23, 7, 27, 11, 3, 19, 29, 13, 21, 5, 25, 9, 1, 17, 30, 14, 22, 6, 26, 10, 2, 18, 24, 8, 16, 0, 20, 4, 12, 28])]
set_option maxHeartbeats 10000000 in
theorem chk5_13 : L5_13.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_14 : List (List ℕ × List ℕ) := [([28, 13, 21, 7, 26, 10, 18, 3, 30, 14, 22, 5, 25, 9, 17, 1, 29, 12, 20, 6, 27, 11, 19, 2, 31, 15, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 0, 16, 8, 24]), ([29, 13, 21, 7, 26, 10, 18, 3, 30, 14, 22, 5, 25, 9, 17, 1, 28, 12, 20, 6, 27, 11, 19, 2, 31, 15, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 16, 0, 8, 24]), ([30, 13, 21, 7, 27, 10, 18, 3, 29, 14, 22, 5, 25, 9, 17, 1, 31, 12, 20, 6, 26, 11, 19, 2, 28, 15, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 0, 16]), ([31, 13, 21, 7, 27, 10, 18, 3, 29, 14, 22, 5, 25, 9, 17, 1, 30, 12, 20, 6, 26, 11, 19, 2, 28, 15, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 16, 0]), ([28, 15, 21, 7, 26, 11, 18, 3, 30, 13, 22, 5, 25, 9, 17, 1, 29, 14, 20, 6, 27, 10, 19, 2, 31, 12, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 0, 16, 8, 24]), ([29, 15, 21, 7, 26, 11, 18, 3, 30, 13, 22, 5, 25, 9, 17, 1, 28, 14, 20, 6, 27, 10, 19, 2, 31, 12, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 4, 20, 16, 0, 8, 24]), ([30, 15, 21, 7, 27, 11, 18, 3, 29, 13, 22, 5, 25, 9, 17, 1, 31, 14, 20, 6, 26, 10, 19, 2, 28, 12, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 0, 16]), ([31, 15, 21, 7, 27, 11, 18, 3, 29, 13, 22, 5, 25, 9, 17, 1, 30, 14, 20, 6, 26, 10, 19, 2, 28, 12, 23, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 6, 22, 18, 2, 10, 26, 28, 12, 20, 4, 24, 8, 16, 0])]
set_option maxHeartbeats 10000000 in
theorem chk5_14 : L5_14.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5_15 : List (List ℕ × List ℕ) := [([28, 13, 23, 7, 26, 10, 19, 3, 30, 14, 21, 5, 25, 9, 17, 1, 29, 12, 22, 6, 27, 11, 18, 2, 31, 15, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 0, 16, 8, 24]), ([29, 13, 23, 7, 26, 10, 19, 3, 30, 14, 21, 5, 25, 9, 17, 1, 28, 12, 22, 6, 27, 11, 18, 2, 31, 15, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 16, 0, 8, 24]), ([30, 13, 23, 7, 27, 10, 19, 3, 29, 14, 21, 5, 25, 9, 17, 1, 31, 12, 22, 6, 26, 11, 18, 2, 28, 15, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 0, 16]), ([31, 13, 23, 7, 27, 10, 19, 3, 29, 14, 21, 5, 25, 9, 17, 1, 30, 12, 22, 6, 26, 11, 18, 2, 28, 15, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 5, 21, 17, 1, 9, 25, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0]), ([28, 15, 23, 7, 26, 11, 19, 3, 30, 13, 21, 5, 25, 9, 17, 1, 29, 14, 22, 6, 27, 10, 18, 2, 31, 12, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 0, 16, 8, 24]), ([29, 15, 23, 7, 26, 11, 19, 3, 30, 13, 21, 5, 25, 9, 17, 1, 28, 14, 22, 6, 27, 10, 18, 2, 31, 12, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 4, 20, 16, 0, 8, 24]), ([30, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 31, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 0, 16]), ([31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0], [31, 15, 23, 7, 27, 11, 19, 3, 29, 13, 21, 5, 25, 9, 17, 1, 30, 14, 22, 6, 26, 10, 18, 2, 28, 12, 20, 4, 24, 8, 16, 0])]
set_option maxHeartbeats 10000000 in
theorem chk5_15 : L5_15.all (fun p => chk 31 Tl5 p.1 p.2) = true := by decide
def L5 : List (List ℕ × List ℕ) := L5_0 ++ L5_1 ++ L5_2 ++ L5_3 ++ L5_4 ++ L5_5 ++ L5_6 ++ L5_7 ++ L5_8 ++ L5_9 ++ L5_10 ++ L5_11 ++ L5_12 ++ L5_13 ++ L5_14 ++ L5_15

set_option maxRecDepth 100000 in
theorem chkall5 : L5.all (fun p => chk 31 Tl5 p.1 p.2) = true := by
  simp only [L5, List.all_append, chk5_0, chk5_1, chk5_2, chk5_3, chk5_4, chk5_5, chk5_6, chk5_7, chk5_8, chk5_9, chk5_10, chk5_11, chk5_12, chk5_13, chk5_14, chk5_15, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem nodup5 : (L5.map fun p => code 31 p.1).Nodup := by decide

set_option maxRecDepth 100000 in
theorem len5 : L5.length = 2 ^ 7 := by decide

set_option maxHeartbeats 10000000 in
theorem cert5 : CertOK (TF 31 Tl5) (fun y z => (RL5.getD y []).getD z false)
    (fun y z => (F 31 (((PL5.getD y []).getD z (0, 0, 0)).1 :: []) 0,
      F 31 (((PL5.getD y []).getD z (0, 0, 0)).2.1 :: []) 0,
      F 31 (((PL5.getD y []).getD z (0, 0, 0)).2.2 :: []) 0))
    (fun y z => (DL5.getD y []).getD z 0) := by
  unfold CertOK; decide

set_option maxHeartbeats 10000000 in
theorem roots5 : ∀ y z : Fin 32, (RL5.getD y []).getD z false = true →
    ∃ i : Fin 7, F 31 R1L5 ⟨i.val % 32, Nat.mod_lt _ (by norm_num)⟩ = y ∧
      F 31 R2L5 ⟨i.val % 32, Nat.mod_lt _ (by norm_num)⟩ = z := by decide

set_option maxHeartbeats 10000000 in
theorem tbl5 : (∀ k : Fin 32, ((TF 31 Tl5 k ⟨0, by norm_num⟩ : Fin 32) : ℕ) = ((k : ℕ) + 1) % 32) ∧
    (∀ x : Fin 32, x.val + 1 = 32 → ∀ y, TF 31 Tl5 x y = y) ∧
    (∀ x y : Fin 32, ∀ hx : x.val + 1 < 32, ∀ hy : y.val + 1 < 32,
      TF 31 Tl5 x ⟨y.val + 1, hy⟩ = TF 31 Tl5 (TF 31 Tl5 x y) ⟨x.val + 1, hx⟩ ∧
        x < TF 31 Tl5 x y) := by decide


theorem final5 (op : Fin (2 ^ 5) → Fin (2 ^ 5) → Fin (2 ^ 5))
    (h1 : ∀ k : Fin (2 ^ 5), ((op k ⟨0, Nat.two_pow_pos 5⟩ : Fin (2 ^ 5)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ 5)
    (h2 : ∀ x y z : Fin (2 ^ 5), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible 5 op = [1, 2, 4, 8, 64, 128].getD 5 0 := by
  have hop : ∀ x y, op x y = TF 31 Tl5 x y :=
    op_eq_tbl (N := 32) (by norm_num) op (TF 31 Tl5) h1 h2 tbl5.1 tbl5.2.1 tbl5.2.2
  have hop' : op = TF 31 Tl5 := funext fun x => funext fun y => hop x y
  subst hop'
  unfold OMA.S_mo_284241.numCompatible
  rw [show [1, 2, 4, 8, 64, 128].getD 5 0 = 2 ^ 7 by rfl]
  apply le_antisymm
  · exact card_le (TF 31 Tl5) 7 (fun i => F 31 R1L5 ⟨i.val % 32, Nat.mod_lt _ (by norm_num)⟩)
      (fun i => F 31 R2L5 ⟨i.val % 32, Nat.mod_lt _ (by norm_num)⟩) _ _ _ cert5 roots5
  · have := card_ge 31 Tl5 L5 chkall5 nodup5
    rw [len5] at this
    exact this

end P284241

open P284241 in
theorem OMA.solution : type_of% @OMA.S_mo_284241.main := by
  intro n op hn h1 h2
  interval_cases n
  · exact final0 op h1 h2
  · exact final1 op h1 h2
  · exact final2 op h1 h2
  · exact final3 op h1 h2
  · exact final4 op h1 h2
  · exact final5 op h1 h2
