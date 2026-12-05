import OMAStatements.S_arxiv_2203_11017

/-!
Proof of OMA.S_arxiv_2203_11017.main (arxiv-2203.11017): for all a, b, c >= 2, the Cartesian product
of three directed cycles has two arc-disjoint hamiltonian paths.

Sources.
* [DMM] I. Darijani, B. Miraftab, D. W. Morris, Arc-disjoint hamiltonian paths in Cartesian products
  of directed cycles, arXiv:2203.11017.
* [P] S. Park, Two arc-disjoint hamiltonian paths in finite two-generated abelian Cayley digraphs,
  arXiv:2605.27241 (preprint, May 2026).
* [CW] S. J. Curran, D. Witte, Hamilton paths in cartesian products of directed cycles,
  Ann. Discrete Math. 27 (1985), 35-74.

Structure of the proof (everything is proved in this file; nothing is taken on trust from the sources).
* Top level `main_final` ([P], theorem on three cycles): classical split on whether `C_m x C_n` has a
  hamiltonian cycle.
  (i) If it has one, `C_(mn) x C_l` is a spanning subdigraph of `C_m x C_n x C_l` (`good_of_hc`), and
      two arc-disjoint hamiltonian paths of `C_(mn) x C_l` (`thm44`) are transported.
  (ii) If it has none, the two paths of `thm44 m n` have no closing arcs, hence form a strongly
      switchable pair (`ss_of_ad`; the lemma is from [P], the proof here is a local one: in-arc
      uniqueness, propagation along (1,-1), endpoint rigidity), and the lifting lemma `lift` of [P]
      stacks translates of the two paths through the l layers.
* `thm44` is [DMM, Theorem 4.4] for all X, Y >= 2: quasi-paths as labellings (`QP`), Housman's coset
  structure, the first-return criterion [DMM, Lemma 4.2] in the form `qp_ham` (the path is
  hamiltonian if a permutation `pi1 L c d` of `ZMod L`, L = lcm X Y, is a single cycle), and
  [DMM, Lemma makedisjoint] (`M4a.makedisjoint`).
* `core`: the existence of the two one-cycle parameter pairs. In [DMM] this rests on [CW, Theorem 7.1
  and Proposition 3.13], quoted there without proof. Here it is replaced by an elementary argument on
  the one-dimensional map `pi1`: the first-return map of `pi1 L c d` to an initial interval is again
  of the form `pi1` on a smaller modulus (one step of the Euclidean algorithm; `M5.induce`,
  `M5.red_c`, `M5.red_Lc`), a mirror symmetry (`M5.mirror`), and explicit witnesses in each case
  (`M5.star_dvd`, `M5.star_str`, `M5.star_n1`).

The file is assembled from blocks (comment lines with BEGIN / END) written by separate AI agents
against a fixed interface and checked together.
-/

open OMA.S_arxiv_2203_11017

namespace A2203

/-- Arc of `C_m □ C_n`. -/
def Arc2 {m n : ℕ} (u v : ZMod m × ZMod n) : Prop :=
  v - u = (1, 0) ∨ v - u = (0, 1)

/-- Hamiltonian path of `C_m □ C_n` (same shape as `IsHamPath`). -/
def IsHam2 {m n : ℕ} (P : Fin (m * n) ≃ ZMod m × ZMod n) : Prop :=
  ∀ i j : Fin (m * n), j.val = i.val + 1 → Arc2 (P i) (P j)

/-- `P` and the translate `Q + c` share no arc. -/
def DisjShift {m n : ℕ} (P Q : Fin (m * n) ≃ ZMod m × ZMod n) (c : ZMod m × ZMod n) : Prop :=
  ∀ i j i' j' : Fin (m * n), j.val = i.val + 1 → j'.val = i'.val + 1 →
    ¬ (P i = Q i' + c ∧ P j = Q j' + c)

/-- First index. -/
def first {N : ℕ} (h : 0 < N) : Fin N := ⟨0, h⟩

/-- Last index. -/
def last {N : ℕ} (h : 0 < N) : Fin N := ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩

/-- Park's `γ = α - β`, `α = τ_P - ι_Q`, `β = τ_Q - ι_P`. -/
def gam {m n : ℕ} (h : 0 < m * n) (P Q : Fin (m * n) ≃ ZMod m × ZMod n) : ZMod m × ZMod n :=
  (P (last h) - Q (first h)) - (Q (last h) - P (first h))

/-- A strongly switchable pair of hamiltonian paths in `C_m □ C_n`. -/
structure SSPair (m n : ℕ) where
  pos : 0 < m * n
  P : Fin (m * n) ≃ ZMod m × ZMod n
  Q : Fin (m * n) ≃ ZMod m × ZMod n
  hamP : IsHam2 P
  hamQ : IsHam2 Q
  disj0 : DisjShift P Q 0
  disjG : DisjShift P Q (gam pos P Q)
  term0 : P (last pos) ≠ Q (last pos)
  termG : P (last pos) ≠ Q (last pos) + gam pos P Q

/-- The conclusion of `main` for one triple (copied verbatim from the statement). -/
def Good (a b c : ℕ) : Prop :=
  ∃ f g : Fin (a * b * c) ≃ V a b c,
    IsHamPath f ∧ IsHamPath g ∧ ∀ i j i' j' : Fin (a * b * c), j.val = i.val + 1 →
      j'.val = i'.val + 1 → ¬ (f i = g i' ∧ f j = g j')

section General
variable {m n : ℕ}

/-- `Fin l ≃ ZMod l` by casting. -/
def zfin (l : ℕ) [NeZero l] : Fin l ≃ ZMod l where
  toFun z := ((z.val : ℕ) : ZMod l)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv z := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt z.isLt])
  right_inv x := by simp

/-- Point of layer `z`. -/
def pt (l : ℕ) (L : ℕ → (Fin (m * n) ≃ ZMod m × ZMod n)) (z : ℕ) (j : Fin (m * n)) : V m n l :=
  ((L z j).1, (L z j).2, ((z : ℕ) : ZMod l))

/-- The layered path. -/
def E (l : ℕ) [NeZero l] (L : ℕ → (Fin (m * n) ≃ ZMod m × ZMod n)) : Fin (m * n * l) ≃ V m n l :=
  (finCongr (Nat.mul_comm (m * n) l)).trans
    ((finProdFinEquiv.symm).trans
      ((Equiv.prodShear (zfin l) (fun z => L z.val)).trans
        ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _))))

theorem E_apply (l : ℕ) [NeZero l] (L : ℕ → (Fin (m * n) ≃ ZMod m × ZMod n)) (hN : 0 < m * n)
    (k : Fin (m * n * l)) :
    E l L k = pt l L (k.val / (m * n)) ⟨k.val % (m * n), Nat.mod_lt _ hN⟩ := by
  rfl

theorem step {N : ℕ} (hN : 0 < N) (i j : ℕ) (h : j = i + 1) :
    (i % N + 1 < N ∧ j / N = i / N ∧ j % N = i % N + 1) ∨
    (i % N = N - 1 ∧ j / N = i / N + 1 ∧ j % N = 0) := by
  have hi := Nat.mod_add_div i N
  have hr := Nat.mod_lt i hN
  by_cases hc : i % N + 1 < N
  · left
    refine ⟨hc, ?_⟩
    have := (Nat.div_mod_unique hN).2 (⟨by omega, hc⟩ : i % N + 1 + N * (i / N) = j ∧ i % N + 1 < N)
    exact ⟨this.1, this.2⟩
  · right
    refine ⟨by omega, ?_⟩
    have hm : N * (i / N + 1) = N * (i / N) + N := Nat.mul_succ _ _
    have := (Nat.div_mod_unique hN).2 (⟨by omega, hN⟩ : 0 + N * (i / N + 1) = j ∧ 0 < N)
    exact ⟨this.1, this.2⟩

theorem layer_inj {l a b : ℕ} (ha : a < l) (hb : b < l) (h : ((a : ℕ) : ZMod l) = ((b : ℕ) : ZMod l)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem arc_h {l : ℕ} {u v : ZMod m × ZMod n} (z : ZMod l) (h : Arc2 u v) :
    Arc ((u.1, u.2, z) : V m n l) (v.1, v.2, z) := by
  unfold Arc2 at h
  unfold Arc
  rcases h with h | h
  · left
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h ⊢
    simp [h.1, h.2]
  · right; left
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h ⊢
    simp [h.1, h.2]

theorem arc_v {l : ℕ} (u : ZMod m × ZMod n) (z : ℕ) :
    Arc ((u.1, u.2, ((z : ℕ) : ZMod l)) : V m n l) (u.1, u.2, ((z + 1 : ℕ) : ZMod l)) := by
  right; right
  simp

theorem ham_E (l : ℕ) [NeZero l] (L : ℕ → (Fin (m * n) ≃ ZMod m × ZMod n)) (hN : 0 < m * n)
    (hL : ∀ z, IsHam2 (L z))
    (hg : ∀ z (a b : Fin (m * n)), a.val = 0 → b.val = m * n - 1 → L (z + 1) a = L z b) :
    IsHamPath (E l L) := by
  intro i j hij
  rw [E_apply l L hN i, E_apply l L hN j]
  rcases step hN i.val j.val hij with ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩
  · unfold pt
    rw [h2]
    exact arc_h _ (hL _ _ _ h3)
  · unfold pt
    rw [h2, hg (i.val / (m * n)) ⟨j.val % (m * n), Nat.mod_lt _ hN⟩
      ⟨i.val % (m * n), Nat.mod_lt _ hN⟩ h3 h1]
    exact arc_v _ _

theorem div_lt_l {l : ℕ} (k : Fin (m * n * l)) : k.val / (m * n) < l :=
  Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using k.isLt)

theorem disj_E (l : ℕ) [NeZero l] (L M : ℕ → (Fin (m * n) ≃ ZMod m × ZMod n)) (hN : 0 < m * n)
    (hd : ∀ z (a b a' b' : Fin (m * n)), b.val = a.val + 1 → b'.val = a'.val + 1 →
      ¬ (L z a = M z a' ∧ L z b = M z b'))
    (ht : ∀ z (a b : Fin (m * n)), a.val = m * n - 1 → b.val = m * n - 1 → L z a ≠ M z b) :
    ∀ i j i' j' : Fin (m * n * l), j.val = i.val + 1 → j'.val = i'.val + 1 →
      ¬ (E l L i = E l M i' ∧ E l L j = E l M j') := by
  intro i j i' j' hj hj' ⟨e1, e2⟩
  rw [E_apply l L hN, E_apply l M hN] at e1 e2
  unfold pt at e1 e2
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨a1, b1, c1⟩ := e1
  obtain ⟨a2, b2, c2⟩ := e2
  have z1 := layer_inj (div_lt_l i) (div_lt_l i') c1
  have z2 := layer_inj (div_lt_l j) (div_lt_l j') c2
  have f1 := Prod.ext a1 b1
  have f2 := Prod.ext a2 b2
  rcases step hN i.val j.val hj with ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases step hN i'.val j'.val hj' with ⟨_, h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · rw [h2, h2', ← z1] at f2
    rw [← z1] at f1
    exact hd _ _ _ _ _ h3 h3' ⟨f1, f2⟩
  · omega
  · omega
  · rw [← z1] at f1
    exact ht _ _ _ h1 h1' f1

end General

section Lift
variable {m n : ℕ}

/-- `P` translated by `c`. -/
def tr (P : Fin (m * n) ≃ ZMod m × ZMod n) (c : ZMod m × ZMod n) : Fin (m * n) ≃ ZMod m × ZMod n :=
  P.trans (Equiv.addRight c)

@[simp] theorem tr_apply (P : Fin (m * n) ≃ ZMod m × ZMod n) (c : ZMod m × ZMod n) (i : Fin (m * n)) :
    tr P c i = P i + c := rfl

/-- Shifts `(p_z, q_z)`: `p_0 = q_0 = 0`, `p_{z+1} = q_z + β`, `q_{z+1} = p_z + α`. -/
def sh {X : Type} [AddCommGroup X] (α β : X) : ℕ → X × X
  | 0 => (0, 0)
  | z + 1 => ((sh α β z).2 + β, (sh α β z).1 + α)

theorem sh_succ {X : Type} [AddCommGroup X] (α β : X) (z : ℕ) :
    sh α β (z + 1) = ((sh α β z).2 + β, (sh α β z).1 + α) := rfl

theorem sh_even {X : Type} [AddCommGroup X] (α β : X) :
    ∀ k : ℕ, (sh α β (2 * k)).2 = (sh α β (2 * k)).1
  | 0 => rfl
  | k + 1 => by
    have ih := sh_even α β k
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, sh_succ, sh_succ]
    simp only
    rw [ih]
    abel

theorem sh_odd {X : Type} [AddCommGroup X] (α β : X) (k : ℕ) :
    (sh α β (2 * k + 1)).2 = (sh α β (2 * k + 1)).1 + (α - β) := by
  rw [sh_succ]
  simp only
  rw [sh_even α β k]
  abel

theorem sh_par {X : Type} [AddCommGroup X] (α β : X) (z : ℕ) :
    (Even z ∧ (sh α β z).2 = (sh α β z).1) ∨
    (¬ Even z ∧ (sh α β z).2 = (sh α β z).1 + (α - β)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · left; exact ⟨⟨k, by ring⟩, sh_even α β k⟩
  · right
    refine ⟨?_, sh_odd α β k⟩
    rw [Nat.not_even_iff_odd]
    exact ⟨k, rfl⟩

/-- `α = τ_P - ι_Q`. -/
def alp (h : SSPair m n) : ZMod m × ZMod n := h.P (last h.pos) - h.Q (first h.pos)

/-- `β = τ_Q - ι_P`. -/
def bet (h : SSPair m n) : ZMod m × ZMod n := h.Q (last h.pos) - h.P (first h.pos)

/-- Shifts for `h`. -/
def shh (h : SSPair m n) (z : ℕ) : (ZMod m × ZMod n) × (ZMod m × ZMod n) := sh (alp h) (bet h) z

/-- Layers of `f`. -/
def Lf (h : SSPair m n) (z : ℕ) : Fin (m * n) ≃ ZMod m × ZMod n :=
  if Even z then tr h.P (shh h z).1 else tr h.Q (shh h z).2

/-- Layers of `g`. -/
def Lg (h : SSPair m n) (z : ℕ) : Fin (m * n) ≃ ZMod m × ZMod n :=
  if Even z then tr h.Q (shh h z).2 else tr h.P (shh h z).1

theorem ham_tr {P : Fin (m * n) ≃ ZMod m × ZMod n} (hP : IsHam2 P) (c : ZMod m × ZMod n) :
    IsHam2 (tr P c) := by
  intro i j hij
  have := hP i j hij
  unfold Arc2 at this ⊢
  simp only [tr_apply]
  rwa [add_sub_add_right_eq_sub]

theorem ham_Lf (h : SSPair m n) (z : ℕ) : IsHam2 (Lf h z) := by
  unfold Lf
  split_ifs
  · exact ham_tr h.hamP _
  · exact ham_tr h.hamQ _

theorem ham_Lg (h : SSPair m n) (z : ℕ) : IsHam2 (Lg h z) := by
  unfold Lg
  split_ifs
  · exact ham_tr h.hamQ _
  · exact ham_tr h.hamP _

theorem glue_Lf (h : SSPair m n) (z : ℕ) (a b : Fin (m * n)) (ha : a.val = 0)
    (hb : b.val = m * n - 1) : Lf h (z + 1) a = Lf h z b := by
  obtain rfl : a = first h.pos := Fin.ext ha
  obtain rfl : b = last h.pos := Fin.ext hb
  unfold Lf shh
  rw [sh_succ]
  by_cases hz : Even z
  · have hz' : ¬ Even (z + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hz
    rw [if_neg hz', if_pos hz]
    simp only [tr_apply, alp]
    abel
  · have hz' : Even (z + 1) := by rw [Nat.even_add_one]; exact hz
    rw [if_pos hz', if_neg hz]
    simp only [tr_apply, bet]
    abel

theorem glue_Lg (h : SSPair m n) (z : ℕ) (a b : Fin (m * n)) (ha : a.val = 0)
    (hb : b.val = m * n - 1) : Lg h (z + 1) a = Lg h z b := by
  obtain rfl : a = first h.pos := Fin.ext ha
  obtain rfl : b = last h.pos := Fin.ext hb
  unfold Lg shh
  rw [sh_succ]
  by_cases hz : Even z
  · have hz' : ¬ Even (z + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hz
    rw [if_neg hz', if_pos hz]
    simp only [tr_apply, bet]
    abel
  · have hz' : Even (z + 1) := by rw [Nat.even_add_one]; exact hz
    rw [if_pos hz', if_neg hz]
    simp only [tr_apply, alp]
    abel

theorem gam_eq (h : SSPair m n) : gam h.pos h.P h.Q = alp h - bet h := rfl

theorem disj_L (h : SSPair m n) (z : ℕ) (a b a' b' : Fin (m * n)) (hb : b.val = a.val + 1)
    (hb' : b'.val = a'.val + 1) : ¬ (Lf h z a = Lg h z a' ∧ Lf h z b = Lg h z b') := by
  rintro ⟨e1, e2⟩
  unfold Lf Lg shh at e1 e2
  rcases sh_par (alp h) (bet h) z with ⟨hz, hq⟩ | ⟨hz, hq⟩
  · rw [if_pos hz, if_pos hz] at e1 e2
    simp only [tr_apply] at e1 e2
    rw [hq] at e1 e2
    apply h.disj0 a b a' b' hb hb'
    rw [add_zero, add_zero]
    exact ⟨add_right_cancel e1, add_right_cancel e2⟩
  · rw [if_neg hz, if_neg hz] at e1 e2
    simp only [tr_apply] at e1 e2
    rw [hq] at e1 e2
    apply h.disjG a' b' a b hb' hb
    rw [gam_eq]
    constructor
    · have : h.P a' + (sh (alp h) (bet h) z).1 =
          h.Q a + (alp h - bet h) + (sh (alp h) (bet h) z).1 := by rw [← e1]; abel
      exact add_right_cancel this
    · have : h.P b' + (sh (alp h) (bet h) z).1 =
          h.Q b + (alp h - bet h) + (sh (alp h) (bet h) z).1 := by rw [← e2]; abel
      exact add_right_cancel this

theorem term_L (h : SSPair m n) (z : ℕ) (a b : Fin (m * n)) (ha : a.val = m * n - 1)
    (hb : b.val = m * n - 1) : Lf h z a ≠ Lg h z b := by
  obtain rfl : a = last h.pos := Fin.ext ha
  obtain rfl : b = last h.pos := Fin.ext hb
  intro e
  unfold Lf Lg shh at e
  rcases sh_par (alp h) (bet h) z with ⟨hz, hq⟩ | ⟨hz, hq⟩
  · rw [if_pos hz, if_pos hz] at e
    simp only [tr_apply] at e
    rw [hq] at e
    exact h.term0 (add_right_cancel e)
  · rw [if_neg hz, if_neg hz] at e
    simp only [tr_apply] at e
    rw [hq] at e
    apply h.termG
    rw [gam_eq]
    have : h.P (last h.pos) + (sh (alp h) (bet h) z).1 =
        h.Q (last h.pos) + (alp h - bet h) + (sh (alp h) (bet h) z).1 := by rw [← e]; abel
    exact add_right_cancel this

end Lift

/-- Lifting (Park): an SS pair in `C_m □ C_n` gives two arc-disjoint hamiltonian paths in
`C_m □ C_n □ C_l`. Layer `z` of `f` is `P + p_z` (z even) / `Q + q_z` (z odd); `g` the other one;
`p_0 = q_0 = 0`, `q_{z+1} = p_z + (τ_P - ι_Q)`, `p_{z+1} = q_z + (τ_Q - ι_P)`. -/
theorem lift (m n l : ℕ) (h : SSPair m n) (hl : 2 ≤ l) : Good m n l := by
  have : NeZero l := ⟨by omega⟩
  exact ⟨E l (Lf h), E l (Lg h), ham_E l _ h.pos (ham_Lf h) (glue_Lf h),
    ham_E l _ h.pos (ham_Lg h) (glue_Lg h), disj_E l _ _ h.pos (disj_L h) (term_L h)⟩

section Swap
variable {m n : ℕ}

/-- Transpose of a labelling. -/
def trp (P : Fin (m * n) ≃ ZMod m × ZMod n) : Fin (n * m) ≃ ZMod n × ZMod m :=
  (finCongr (Nat.mul_comm n m)).trans (P.trans (Equiv.prodComm _ _))

@[simp] theorem trp_apply (P : Fin (m * n) ≃ ZMod m × ZMod n) (i : Fin (n * m)) :
    trp P i = (P (finCongr (Nat.mul_comm n m) i)).swap := rfl

theorem swap_add_swap (x c : ZMod m × ZMod n) : x.swap + c.swap = (x + c).swap := rfl

theorem swap_zero' : (0 : ZMod m × ZMod n).swap = 0 := rfl

theorem arc2_swap {u v : ZMod m × ZMod n} (h : Arc2 u v) : Arc2 u.swap v.swap := by
  unfold Arc2 at h ⊢
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap] at h ⊢
  rcases h with h | h
  · right; exact ⟨h.2, h.1⟩
  · left; exact ⟨h.2, h.1⟩

theorem ham_trp {P : Fin (m * n) ≃ ZMod m × ZMod n} (hP : IsHam2 P) : IsHam2 (trp P) := by
  intro i j hij
  simp only [trp_apply]
  exact arc2_swap (hP _ _ (by simpa using hij))

theorem disj_trp {P Q : Fin (m * n) ≃ ZMod m × ZMod n} {c : ZMod m × ZMod n}
    (hd : DisjShift P Q c) : DisjShift (trp P) (trp Q) c.swap := by
  intro i j i' j' hj hj' ⟨e1, e2⟩
  simp only [trp_apply, swap_add_swap] at e1 e2
  exact hd _ _ _ _ (by simpa using hj) (by simpa using hj')
    ⟨Prod.swap_injective e1, Prod.swap_injective e2⟩

theorem cast_first (hp : 0 < n * m) (hq : 0 < m * n) :
    finCongr (Nat.mul_comm n m) (first hp) = first hq := Fin.ext rfl

theorem cast_last (hp : 0 < n * m) (hq : 0 < m * n) :
    finCongr (Nat.mul_comm n m) (last hp) = last hq := Fin.ext (by simp [last, Nat.mul_comm])

theorem gam_trp (P Q : Fin (m * n) ≃ ZMod m × ZMod n) (hp : 0 < n * m) (hq : 0 < m * n) :
    gam hp (trp P) (trp Q) = (gam hq P Q).swap := by
  unfold gam
  simp only [trp_apply, cast_first hp hq, cast_last hp hq]
  rfl

end Swap

/-- Transposing `C_m □ C_n`. -/
def SSPair.swap {m n : ℕ} (h : SSPair m n) : SSPair n m where
  pos := by rw [Nat.mul_comm]; exact h.pos
  P := trp h.P
  Q := trp h.Q
  hamP := ham_trp h.hamP
  hamQ := ham_trp h.hamQ
  disj0 := by
    have := disj_trp h.disj0
    rwa [swap_zero'] at this
  disjG := by
    rw [gam_trp _ _ _ h.pos]
    exact disj_trp h.disjG
  term0 := by
    simp only [trp_apply, cast_last _ h.pos]
    intro e
    exact h.term0 (Prod.swap_injective e)
  termG := by
    rw [gam_trp _ _ _ h.pos]
    simp only [trp_apply, cast_last _ h.pos, swap_add_swap]
    intro e
    exact h.termG (Prod.swap_injective e)

theorem good_perm {a b c a' b' c' : ℕ} (hN : a' * b' * c' = a * b * c) (σ : V a b c ≃ V a' b' c')
    (hσ : ∀ u v, Arc u v → Arc (σ u) (σ v)) : Good a b c → Good a' b' c' := by
  rintro ⟨f, g, hf, hg, hd⟩
  refine ⟨(finCongr hN).trans (f.trans σ), (finCongr hN).trans (g.trans σ), ?_, ?_, ?_⟩
  · intro i j hij
    exact hσ _ _ (hf _ _ (by simpa using hij))
  · intro i j hij
    exact hσ _ _ (hg _ _ (by simpa using hij))
  · intro i j i' j' hj hj' ⟨e1, e2⟩
    simp only [Equiv.trans_apply] at e1 e2
    exact hd _ _ _ _ (by simpa using hj) (by simpa using hj') ⟨σ.injective e1, σ.injective e2⟩

/-- Swap the first two coordinates. -/
def s12 (a b c : ℕ) : V a b c ≃ V b a c where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swap the last two coordinates. -/
def s23 (a b c : ℕ) : V a b c ≃ V a c b where
  toFun v := (v.1, v.2.2, v.2.1)
  invFun v := (v.1, v.2.2, v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arc_s12 {a b c : ℕ} (u v : V a b c) (h : Arc u v) : Arc (s12 a b c u) (s12 a b c v) := by
  unfold Arc at h ⊢
  simp only [s12, Equiv.coe_fn_mk, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h ⊢
  rcases h with h | h | h
  · right; left; exact ⟨h.2.1, h.1, h.2.2⟩
  · left; exact ⟨h.2.1, h.1, h.2.2⟩
  · right; right; exact ⟨h.2.1, h.1, h.2.2⟩

theorem arc_s23 {a b c : ℕ} (u v : V a b c) (h : Arc u v) : Arc (s23 a b c u) (s23 a b c v) := by
  unfold Arc at h ⊢
  simp only [s23, Equiv.coe_fn_mk, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h ⊢
  rcases h with h | h | h
  · left; exact ⟨h.1, h.2.2, h.2.1⟩
  · right; right; exact ⟨h.1, h.2.2, h.2.1⟩
  · right; left; exact ⟨h.1, h.2.2, h.2.1⟩

theorem good_swap12 {a b c : ℕ} : Good a b c → Good b a c :=
  good_perm (by rw [Nat.mul_comm b a]) (s12 a b c) arc_s12

theorem good_swap23 {a b c : ℕ} : Good a b c → Good a c b :=
  good_perm (by rw [Nat.mul_assoc, Nat.mul_comm c b, ← Nat.mul_assoc]) (s23 a b c) arc_s23

theorem main_of_good (H : ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → Good a b c) :
    type_of% @OMA.S_arxiv_2203_11017.main :=
  H

theorem main_of_cover
    (H : ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c →
      Nonempty (SSPair a b) ∨ Nonempty (SSPair a c) ∨ Nonempty (SSPair b c)) :
    type_of% @OMA.S_arxiv_2203_11017.main := by
  apply main_of_good
  intro a b c ha hb hc
  rcases H a b c ha hb hc with h | h | h
  · obtain ⟨h⟩ := h
    exact lift a b c h hc
  · obtain ⟨h⟩ := h
    exact good_swap23 (lift a c b h hb)
  · obtain ⟨h⟩ := h
    exact good_swap12 (good_swap23 (lift b c a h ha))

/-! Shared definitions for the 2D side (fixed interface; do not change). -/

/-- `P` has no closing arc from its last vertex to its first vertex. -/
def NoClose {m n : ℕ} (h : 0 < m * n) (P : Fin (m * n) ≃ ZMod m × ZMod n) : Prop :=
  ¬ Arc2 (P (last h)) (P (first h))

/-- Hamiltonian cycle of `C_m □ C_n`: a hamiltonian path with a closing arc. -/
def IsHC2 {m n : ℕ} (H : Fin (m * n) ≃ ZMod m × ZMod n) : Prop :=
  IsHam2 H ∧ ∃ h : 0 < m * n, Arc2 (H (last h)) (H (first h))

/-- Two arc-disjoint hamiltonian paths of `C_X □ C_Y`. -/
structure ADPair (X Y : ℕ) where
  P : Fin (X * Y) ≃ ZMod X × ZMod Y
  Q : Fin (X * Y) ≃ ZMod X × ZMod Y
  hamP : IsHam2 P
  hamQ : IsHam2 Q
  disj : DisjShift P Q 0

-- ==== MODULES BELOW THIS LINE ====


-- ==== M2 BEGIN ====

namespace M2

variable {m n : ℕ}

/-- The unit vector `a = (1, 0)`. -/
def ea : ZMod m × ZMod n := (1, 0)

/-- The unit vector `b = (0, 1)`. -/
def eb : ZMod m × ZMod n := (0, 1)

theorem ea_ne_eb (hm : 2 ≤ m) : (ea : ZMod m × ZMod n) ≠ eb := by
  have : Fact (1 < m) := ⟨hm⟩
  intro h
  have h1 := congrArg Prod.fst h
  simp [ea, eb] at h1

/-- `x` travels `s` in `P`: the path has the arc `(x, x + s)`. -/
def Tr (P : Fin (m * n) ≃ ZMod m × ZMod n) (x s : ZMod m × ZMod n) : Prop :=
  ∃ i j : Fin (m * n), j.val = i.val + 1 ∧ P i = x ∧ P j = x + s

theorem arc2_iff (u v : ZMod m × ZMod n) : Arc2 u v ↔ v = u + ea ∨ v = u + eb := by
  unfold Arc2 ea eb
  rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add']

/-- In-arc uniqueness (L2.1). -/
theorem in_uniq {P : Fin (m * n) ≃ ZMod m × ZMod n} {x y s t : ZMod m × ZMod n}
    (h1 : Tr P x s) (h2 : Tr P y t) (he : x + s = y + t) : x = y := by
  obtain ⟨i, j, hij, hi, hj⟩ := h1
  obtain ⟨i', j', hij', hi', hj'⟩ := h2
  have hjj : j = j' := P.injective (by rw [hj, hj', he])
  have hii : i = i' := Fin.ext (by have := congrArg Fin.val hjj; omega)
  rw [← hi, ← hi', hii]

/-- The first vertex has no in-arc (L2.1). -/
theorem no_in_first {P : Fin (m * n) ≃ ZMod m × ZMod n} (h : 0 < m * n)
    {x s : ZMod m × ZMod n} (h1 : Tr P x s) : x + s ≠ P (first h) := by
  obtain ⟨i, j, hij, _, hj⟩ := h1
  intro he
  have hj0 : j = first h := P.injective (by rw [hj, he])
  have e1 := congrArg Fin.val hj0
  have e2 : (first h).val = 0 := rfl
  omega

/-- Every vertex but the last one travels `a` or `b` (L2.2). -/
theorem out_exists {P : Fin (m * n) ≃ ZMod m × ZMod n} (hP : IsHam2 P) (h : 0 < m * n)
    {x : ZMod m × ZMod n} (hx : x ≠ P (last h)) : Tr P x ea ∨ Tr P x eb := by
  obtain ⟨i, hPi⟩ : ∃ i, P i = x := ⟨P.symm x, P.apply_symm_apply x⟩
  have hne : i.val ≠ m * n - 1 := by
    intro he
    apply hx
    have hil : i = last h := Fin.ext he
    rw [← hPi, hil]
  have hlt : i.val + 1 < m * n := by have := i.isLt; omega
  have harc := hP i ⟨i.val + 1, hlt⟩ rfl
  rw [arc2_iff] at harc
  rcases harc with hh | hh
  · exact Or.inl ⟨i, ⟨i.val + 1, hlt⟩, rfl, hPi, by rw [hh, hPi]⟩
  · exact Or.inr ⟨i, ⟨i.val + 1, hlt⟩, rfl, hPi, by rw [hh, hPi]⟩

/-- Propagation (L2.3): if `x` travels `s`, then `x + s - t` travels `s` or is the last vertex. -/
theorem prop {P : Fin (m * n) ≃ ZMod m × ZMod n} (hm : 2 ≤ m) (hP : IsHam2 P) (h : 0 < m * n)
    {x s t : ZMod m × ZMod n} (hst : (s = ea ∧ t = eb) ∨ (s = eb ∧ t = ea)) (h1 : Tr P x s)
    (hx : x + s - t ≠ P (last h)) : Tr P (x + s - t) s := by
  have hne : s ≠ t := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ea_ne_eb hm
    · exact (ea_ne_eb hm).symm
  have key : ¬ Tr P (x + s - t) t := by
    intro h2
    have e1 : x + s - t = x := in_uniq h2 h1 (by rw [sub_add_cancel])
    rw [add_sub_assoc] at e1
    have e2 : s - t = 0 := add_left_cancel (e1.trans (add_zero x).symm)
    exact hne (sub_eq_zero.mp e2)
  rcases out_exists hP h hx with h2 | h2 <;>
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact absurd h2 key
  · exact absurd h2 key
  · exact h2

/-- Arc-disjointness in the `Tr` view. -/
theorem disj0 {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hd : DisjShift P Q 0)
    {x s : ZMod m × ZMod n} (h1 : Tr P x s) (h2 : Tr Q x s) : False := by
  obtain ⟨i, j, hij, hi, hj⟩ := h1
  obtain ⟨i', j', hij', hi', hj'⟩ := h2
  exact hd i j i' j' hij hij' ⟨by rw [hi, hi', add_zero], by rw [hj, hj', add_zero]⟩

theorem disj_symm {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hd : DisjShift P Q 0) :
    DisjShift Q P 0 := by
  rintro i j i' j' hij hij' ⟨h1, h2⟩
  refine hd i' j' i j hij' hij ⟨?_, ?_⟩
  · rw [add_zero] at h1 ⊢
    exact h1.symm
  · rw [add_zero] at h2 ⊢
    exact h2.symm

/-- Disjointness of `P` and `Q + c` from the `Tr` view. -/
theorem disj_of {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hP : IsHam2 P) (c : ZMod m × ZMod n)
    (H : ∀ x σ, (σ = ea ∨ σ = eb) → Tr P x σ → Tr Q (x - c) σ → False) :
    DisjShift P Q c := by
  rintro i j i' j' hij hij' ⟨h1, h2⟩
  have hq1 : Q i' = P i - c := by rw [h1, add_sub_cancel_right]
  have hq2 : Q j' = P j - c := by rw [h2, add_sub_cancel_right]
  have harc := hP i j hij
  rw [arc2_iff] at harc
  rcases harc with hh | hh
  · exact H (P i) ea (Or.inl rfl) ⟨i, j, hij, rfl, hh⟩
      ⟨i', j', hij', hq1, by rw [hq2, hh]; abel⟩
  · exact H (P i) eb (Or.inr rfl) ⟨i, j, hij, rfl, hh⟩
      ⟨i', j', hij', hq1, by rw [hq2, hh]; abel⟩

/-- Key step of endpoint rigidity (L2.4). -/
theorem rig_key {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hP : IsHam2 P) (hQ : IsHam2 Q)
    (hd : DisjShift P Q 0) (h : 0 < m * n) (cP : NoClose h P) {u t : ZMod m × ZMod n}
    (ht : t = ea ∨ t = eb) (hu : u + t = P (first h)) (hn : ¬ Tr Q u t) :
    u = Q (last h) ∧ u ≠ P (last h) := by
  have cP' : ¬ Arc2 (P (last h)) (P (first h)) := cP
  have huP : u ≠ P (last h) := by
    intro he
    apply cP'
    rw [arc2_iff, ← he, ← hu]
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨?_, huP⟩
  by_contra huQ
  rcases out_exists hP h huP with h1 | h1 <;>
    rcases out_exists hQ h huQ with h2 | h2
  · exact disj0 hd h1 h2
  · rcases ht with rfl | rfl
    · exact no_in_first h h1 hu
    · exact hn h2
  · rcases ht with rfl | rfl
    · exact hn h2
    · exact no_in_first h h1 hu
  · exact disj0 hd h1 h2

/-- Endpoint rigidity (L2.4, L2.5). -/
theorem rig {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hm : 2 ≤ m) (hP : IsHam2 P)
    (hQ : IsHam2 Q) (hd : DisjShift P Q 0) (h : 0 < m * n) (cP : NoClose h P) :
    Q (last h) ≠ P (last h) ∧
      (P (first h) = Q (last h) + ea ∨ P (first h) = Q (last h) + eb) := by
  by_cases hA : Tr Q (P (first h) - ea) ea
  · have hB : ¬ Tr Q (P (first h) - eb) eb := by
      intro hB
      have e1 := in_uniq hA hB (by rw [sub_add_cancel, sub_add_cancel])
      exact ea_ne_eb hm (sub_right_inj.mp e1)
    obtain ⟨h1, h2⟩ := rig_key hP hQ hd h cP (Or.inr rfl) (sub_add_cancel _ _) hB
    refine ⟨fun e => h2 (h1.trans e), Or.inr ?_⟩
    rw [← h1, sub_add_cancel]
  · obtain ⟨h1, h2⟩ := rig_key hP hQ hd h cP (Or.inl rfl) (sub_add_cancel _ _) hA
    refine ⟨fun e => h2 (h1.trans e), Or.inl ?_⟩
    rw [← h1, sub_add_cancel]

/-- Disjointness of `P` and `Q + γ` when `γ = s' - s ≠ 0` (L2.6). -/
theorem disjG_gen {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (hm : 2 ≤ m) (hP : IsHam2 P)
    (hQ : IsHam2 Q) (hd : DisjShift P Q 0) (h : 0 < m * n) {s s' : ZMod m × ZMod n}
    (hs : (s = ea ∧ s' = eb) ∨ (s = eb ∧ s' = ea))
    (hιQ : Q (first h) = P (last h) + s) (hιP : P (first h) = Q (last h) + s') :
    DisjShift P Q (s' - s) := by
  have hs' : (s' = ea ∧ s = eb) ∨ (s' = eb ∧ s = ea) := by
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr ⟨e2, e1⟩
    · exact Or.inl ⟨e2, e1⟩
  apply disj_of hP
  intro x σ hσ h1 h2
  have hσ' : σ = s ∨ σ = s' := by
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hσ with e3 | e3
    · exact Or.inl (e3.trans e1.symm)
    · exact Or.inr (e3.trans e2.symm)
    · exact Or.inr (e3.trans e2.symm)
    · exact Or.inl (e3.trans e1.symm)
  rcases hσ' with e | e
  · rw [e] at h1 h2
    by_cases hx : x + s - s' = P (last h)
    · exact no_in_first h h2 (by rw [hιQ, ← hx]; abel)
    · have h3 := prop hm hP h hs h1 hx
      rw [show x + s - s' = x - (s' - s) by abel] at h3
      exact disj0 hd h3 h2
  · rw [e] at h1 h2
    by_cases hy : x - (s' - s) + s' - s = Q (last h)
    · exact no_in_first h h1 (by rw [hιP, ← hy]; abel)
    · have h3 := prop hm hQ h hs' h2 hy
      rw [show x - (s' - s) + s' - s = x by abel] at h3
      exact disj0 hd h1 h3

/-- Terminal inequality for `γ = s' - s` (L2.6). -/
theorem termG_gen {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (h : 0 < m * n) (cP : NoClose h P)
    {s s' : ZMod m × ZMod n} (hsab : s = ea ∨ s = eb)
    (hιP : P (first h) = Q (last h) + s') :
    P (last h) ≠ Q (last h) + (s' - s) := by
  have cP' : ¬ Arc2 (P (last h)) (P (first h)) := cP
  intro he
  apply cP'
  rw [arc2_iff]
  have e1 : P (first h) = P (last h) + s := by rw [hιP, he]; abel
  rcases hsab with rfl | rfl
  · exact Or.inl e1
  · exact Or.inr e1

theorem gam_val {P Q : Fin (m * n) ≃ ZMod m × ZMod n} (h : 0 < m * n) {s s' : ZMod m × ZMod n}
    (hιQ : Q (first h) = P (last h) + s) (hιP : P (first h) = Q (last h) + s') :
    gam h P Q = s' - s := by
  unfold gam
  rw [hιQ, hιP]
  abel

end M2

/-- Park lem:two-cycle-strong, local version: an arc-disjoint pair of hamiltonian paths
without closing arcs is strongly switchable. -/
theorem ss_of_ad {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (P Q : Fin (m * n) ≃ ZMod m × ZMod n)
    (hP : IsHam2 P) (hQ : IsHam2 Q) (hd : DisjShift P Q 0)
    (h : 0 < m * n) (cP : NoClose h P) (cQ : NoClose h Q) : Nonempty (SSPair m n) := by
  have _ : 2 ≤ n := hn
  obtain ⟨t0, hιP⟩ := M2.rig hm hP hQ hd h cP
  obtain ⟨_, hιQ⟩ := M2.rig hm hQ hP (M2.disj_symm hd) h cQ
  have t0' : P (last h) ≠ Q (last h) := fun e => t0 e.symm
  rcases hιQ with e1 | e1 <;> rcases hιP with e2 | e2 <;>
    refine ⟨⟨h, P, Q, hP, hQ, hd, ?_, t0', ?_⟩⟩ <;> rw [M2.gam_val h e1 e2]
  · rw [sub_self]
    exact hd
  · rw [sub_self, add_zero]
    exact t0'
  · exact M2.disjG_gen hm hP hQ hd h (Or.inl ⟨rfl, rfl⟩) e1 e2
  · exact M2.termG_gen h cP (Or.inl rfl) e2
  · exact M2.disjG_gen hm hP hQ hd h (Or.inr ⟨rfl, rfl⟩) e1 e2
  · exact M2.termG_gen h cP (Or.inr rfl) e2
  · rw [sub_self]
    exact hd
  · rw [sub_self, add_zero]
    exact t0'

-- ==== M2 END ====

-- ==== M3 BEGIN ====
namespace M3

variable {m n l : ℕ}

/-- The cycle `ZMod (m * n)` mapped onto `C_m □ C_n` along `H`. -/
def psi [NeZero (m * n)] (H : Fin (m * n) ≃ ZMod m × ZMod n) : ZMod (m * n) ≃ ZMod m × ZMod n :=
  (zfin (m * n)).symm.trans H

/-- The embedding `φ (k, z) = (H k, z)` of `C_N □ C_l` into `C_m □ C_n □ C_l`. -/
def phi [NeZero (m * n)] (H : Fin (m * n) ≃ ZMod m × ZMod n) :
    ZMod (m * n) × ZMod l ≃ V m n l :=
  (Equiv.prodCongr (psi H) (Equiv.refl (ZMod l))).trans (Equiv.prodAssoc _ _ _)

theorem phi_apply [NeZero (m * n)] (H : Fin (m * n) ≃ ZMod m × ZMod n)
    (x : ZMod (m * n) × ZMod l) :
    phi H x = ((psi H x.1).1, (psi H x.1).2, x.2) := rfl

theorem hc_next (H : Fin (m * n) ≃ ZMod m × ZMod n) (hH : IsHC2 H) (hN : 0 < m * n)
    (k : Fin (m * n)) :
    Arc2 (H k) (H ⟨(k.val + 1) % (m * n), Nat.mod_lt _ hN⟩) := by
  obtain ⟨hham, h, hc⟩ := hH
  by_cases hk : k.val + 1 < m * n
  · apply hham
    simp [Nat.mod_eq_of_lt hk]
  · have e1 : k = last h := Fin.ext (by simp only [last]; omega)
    have e2 : (⟨(k.val + 1) % (m * n), Nat.mod_lt _ hN⟩ : Fin (m * n)) = first h := by
      apply Fin.ext
      have hk' : k.val + 1 = m * n := by omega
      simp only [first]
      rw [hk', Nat.mod_self]
    rw [e2, e1]
    exact hc

theorem psi_succ [NeZero (m * n)] (H : Fin (m * n) ≃ ZMod m × ZMod n) (hH : IsHC2 H)
    (a : ZMod (m * n)) : Arc2 (psi H a) (psi H (a + 1)) := by
  have hN : 0 < m * n := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : psi H a = H ⟨a.val, ZMod.val_lt a⟩ := rfl
  have h2 : psi H (a + 1) = H ⟨(a.val + 1) % (m * n), Nat.mod_lt _ hN⟩ := by
    simp only [psi, Equiv.trans_apply]
    congr 1
    apply Fin.ext
    show (a + 1).val = _
    have e : a + 1 = (((a.val + 1 : ℕ)) : ZMod (m * n)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e, ZMod.val_natCast]
  rw [h1, h2]
  exact hc_next H hH hN _

theorem arc_phi [NeZero (m * n)] (H : Fin (m * n) ≃ ZMod m × ZMod n) (hH : IsHC2 H)
    (x y : ZMod (m * n) × ZMod l) (h : Arc2 x y) : Arc (phi H x) (phi H y) := by
  rcases h with h | h
  · have e1 : y.1 = x.1 + 1 := by
      have := congrArg Prod.fst h
      simp only [Prod.fst_sub] at this
      exact sub_eq_iff_eq_add'.1 this
    have e2 : y.2 = x.2 := by
      have := congrArg Prod.snd h
      simp only [Prod.snd_sub] at this
      exact sub_eq_zero.1 this
    rw [phi_apply, phi_apply, e1, e2]
    exact arc_h x.2 (psi_succ H hH x.1)
  · have e1 : y.1 = x.1 := by
      have := congrArg Prod.fst h
      simp only [Prod.fst_sub] at this
      exact sub_eq_zero.1 this
    have e2 : y.2 = x.2 + 1 := by
      have := congrArg Prod.snd h
      simp only [Prod.snd_sub] at this
      exact sub_eq_iff_eq_add'.1 this
    rw [phi_apply, phi_apply, e1, e2]
    right; right
    simp

end M3

theorem good_of_hc {m n l : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hl : 2 ≤ l)
    (H : Fin (m * n) ≃ ZMod m × ZMod n) (hH : IsHC2 H) (A : ADPair (m * n) l) : Good m n l := by
  have _hl2 : 2 ≤ l := hl
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  refine ⟨A.P.trans (M3.phi H), A.Q.trans (M3.phi H), ?_, ?_, ?_⟩
  · intro i j hij
    exact M3.arc_phi H hH _ _ (A.hamP i j hij)
  · intro i j hij
    exact M3.arc_phi H hH _ _ (A.hamQ i j hij)
  · intro i j i' j' hj hj' ⟨e1, e2⟩
    simp only [Equiv.trans_apply] at e1 e2
    have hd := A.disj i j i' j' hj hj'
    simp only [add_zero] at hd
    exact hd ⟨(M3.phi H).injective e1, (M3.phi H).injective e2⟩
-- ==== M3 END ====

-- ==== M5 BEGIN ====
/-- `π_{c,d} = R_c ∘ σ_d` on `ZMod L`: `0 ↦ c + d`, `r ↦ r + c - 1` for `1 ≤ r.val ≤ d`,
`r ↦ r + c` for `r.val > d`. -/
def pi1 (L : ℕ) (c : ZMod L) (d : ℕ) (r : ZMod L) : ZMod L :=
  if r = 0 then c + (d : ZMod L) else if r.val ≤ d then r + c - 1 else r + c

/-- Every point reaches `0` (for the permutation `pi1 L c d` of `ZMod L`, `L ≥ 1`, this is
"`π_{c,d}` is a single cycle"; only this direction is ever used). -/
def OneCycle {L : ℕ} (f : ZMod L → ZMod L) : Prop :=
  ∀ r : ZMod L, ∃ k : ℕ, f^[k] r = 0

/-- `κ ≡ gcd X Y (mod X)` and `κ ≡ 0 (mod Y)`, i.e. `g • (1,0) = κ • (1,-1)` in `ZMod X × ZMod Y`. -/
def IsKappa (X Y κ : ℕ) : Prop :=
  ((κ : ℕ) : ZMod X) = ((Nat.gcd X Y : ℕ) : ZMod X) ∧ ((κ : ℕ) : ZMod Y) = 0

namespace M5

-- ==== M5a BEGIN ====

/-- `σ_d` on naturals: `0 ↦ d`, `n ↦ n - 1` for `1 ≤ n ≤ d`, `n ↦ n` otherwise. -/
def sigd (d n : ℕ) : ℕ := if n = 0 then d else if n ≤ d then n - 1 else n

theorem sigd_lt {A d n : ℕ} (hd : d < A) (hn : n < A) : sigd d n < A := by
  unfold sigd; split_ifs <;> omega

theorem pi1_val {L : ℕ} (c : ZMod L) (d n : ℕ) (hn : n < L) :
    pi1 L c d (n : ZMod L) = ((sigd d n : ℕ) : ZMod L) + c := by
  have hv : (n : ZMod L).val = n := ZMod.val_cast_of_lt hn
  unfold pi1 sigd
  by_cases h0 : n = 0
  · subst h0
    rw [Nat.cast_zero, if_pos rfl, if_pos rfl]
    ring
  · have hne : (n : ZMod L) ≠ 0 := by
      intro h
      have h2 := congrArg ZMod.val h
      rw [hv, ZMod.val_zero] at h2
      exact h0 h2
    rw [if_neg hne, if_neg h0, hv]
    by_cases h1 : n ≤ d
    · rw [if_pos h1, if_pos h1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    · rw [if_neg h1, if_neg h1]

theorem pi1_small {A B : ℕ} (d n : ℕ) (hn : n < A) :
    pi1 A (B : ZMod A) d (n : ZMod A) = ((sigd d n + B : ℕ) : ZMod A) := by
  rw [pi1_val (B : ZMod A) d n hn, Nat.cast_add]

theorem pi1_out {L A : ℕ} (c : ZMod L) (d : ℕ) (r : ZMod L) (hd : d < A) (hr : A ≤ r.val) :
    pi1 L c d r = r + c := by
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [ZMod.val_zero] at hr
    omega
  unfold pi1
  rw [if_neg h0, if_neg (by omega)]

/-- Generic transfer (Kac counting): a one-cycle first-return map on `[0, A)` gives a one-cycle
map on `ZMod L`. -/
theorem transfer {L A B : ℕ} (c : ZMod L) (d : ℕ) (s : ℕ → ℕ) (hA : 0 < A) (hAL : A ≤ L)
    (hd : d < A) (hs1 : ∀ y < A, 1 ≤ s y)
    (hland : ∀ y < A, (y : ZMod L) + (s y : ZMod L) * c = (((y + B) % A : ℕ) : ZMod L))
    (hsum : ∑ y ∈ Finset.range A, s y = L)
    (hcov : ∀ z : ZMod L, ∃ j : ℕ, (z - (j : ZMod L) * c).val < A)
    (h : OneCycle (pi1 A (B : ZMod A) d)) : OneCycle (pi1 L c d) := by
  classical
  have : NeZero L := ⟨by omega⟩
  have : NeZero A := ⟨by omega⟩
  have hlandI : ∀ y < A, ((y : ZMod L) + (s y : ZMod L) * c).val < A := by
    intro y hy
    have hm := Nat.mod_lt (y + B) hA
    rw [hland y hy, ZMod.val_cast_of_lt (by omega)]
    exact hm
  have back : ∀ z : ZMod L, ∃ n < A, ∃ j < s n, z = (n : ZMod L) + (j : ZMod L) * c ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ j → A ≤ ((n : ZMod L) + (i : ZMod L) * c).val := by
    intro z
    have hex := hcov z
    obtain ⟨j, hj, hmin⟩ : ∃ j : ℕ, (z - (j : ZMod L) * c).val < A ∧
        ∀ i : ℕ, i < j → A ≤ (z - (i : ZMod L) * c).val :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.1 (Nat.find_min hex hi)⟩
    obtain ⟨n, hn⟩ : ∃ n, n = (z - (j : ZMod L) * c).val := ⟨_, rfl⟩
    have hzn : z = (n : ZMod L) + (j : ZMod L) * c := by
      rw [hn, ZMod.natCast_zmod_val]
      ring
    rw [← hn] at hj
    have hgood : ∀ i : ℕ, 1 ≤ i → i ≤ j → A ≤ ((n : ZMod L) + (i : ZMod L) * c).val := by
      intro i hi1 hij
      by_cases hie : i = j
      · rw [hie, ← hzn]
        have h0 := hmin 0 (by omega)
        rwa [Nat.cast_zero, zero_mul, sub_zero] at h0
      · have h0 := hmin (j - i) (by omega)
        have e : z - ((j - i : ℕ) : ZMod L) * c = (n : ZMod L) + (i : ZMod L) * c := by
          rw [hzn, Nat.cast_sub (by omega)]
          ring
        rwa [e] at h0
    refine ⟨n, hj, j, ?_, hzn, hgood⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hgood (s n) (hs1 n hj) hcon
    have h2 := hlandI n hj
    omega
  have kac : ∀ n < A, ∀ j : ℕ, 1 ≤ j → j < s n → A ≤ ((n : ZMod L) + (j : ZMod L) * c).val := by
    intro n₀ hn₀ j₀ hj1 hjs
    by_contra hbad
    rw [not_le] at hbad
    let U := (Finset.range A).sigma fun n => Finset.range (s n)
    let T := U.filter fun p => ∀ i : ℕ, 1 ≤ i → i ≤ p.2 → A ≤ ((p.1 : ZMod L) + (i : ZMod L) * c).val
    have hU : U.card = L := by
      simp only [U, Finset.card_sigma, Finset.card_range, hsum]
    have hTU : T.card < U.card := by
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      refine ⟨⟨n₀, j₀⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hn₀, Finset.mem_range.2 hjs⟩, ?_⟩
      intro hall
      exact absurd (hall j₀ hj1 le_rfl) (not_le.2 hbad)
    have hsurj : (Finset.univ : Finset (ZMod L)) ⊆
        T.image fun p => (p.1 : ZMod L) + (p.2 : ZMod L) * c := by
      intro z _
      obtain ⟨n, hn, j, hj, hz, hg⟩ := back z
      rw [Finset.mem_image]
      exact ⟨⟨n, j⟩, Finset.mem_filter.2
        ⟨Finset.mem_sigma.2 ⟨Finset.mem_range.2 hn, Finset.mem_range.2 hj⟩, hg⟩, hz.symm⟩
    have h1 := Finset.card_le_card hsurj
    have h2 := Finset.card_image_le (s := T)
      (f := fun p : (Σ _ : ℕ, ℕ) => (p.1 : ZMod L) + (p.2 : ZMod L) * c)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  have step : ∀ n < A, ∀ j i : ℕ, 1 ≤ i → i + j ≤ s n →
      (pi1 L c d)^[j] ((n : ZMod L) + (i : ZMod L) * c) =
        (n : ZMod L) + ((i + j : ℕ) : ZMod L) * c := by
    intro n hn j
    induction j with
    | zero => intro i _ _; simp
    | succ j ih =>
      intro i hi hij
      have hout := kac n hn i hi (by omega)
      rw [Function.iterate_succ_apply, pi1_out c d _ hd hout]
      have e : (n : ZMod L) + (i : ZMod L) * c + c = (n : ZMod L) + ((i + 1 : ℕ) : ZMod L) * c := by
        push_cast
        ring
      rw [e, ih (i + 1) (by omega) (by omega), show i + 1 + j = i + (j + 1) by omega]
  have ret : ∀ n < A, (pi1 L c d)^[s (sigd d n)] (n : ZMod L) =
      (((pi1 A (B : ZMod A) d (n : ZMod A)).val : ℕ) : ZMod L) := by
    intro n hn
    have hσ : sigd d n < A := sigd_lt hd hn
    have hs := hs1 _ hσ
    obtain ⟨k, hk⟩ : ∃ k, s (sigd d n) = k + 1 := ⟨s (sigd d n) - 1, by omega⟩
    have hst := step (sigd d n) hσ k 1 le_rfl (by omega)
    rw [Nat.cast_one, one_mul] at hst
    rw [hk, Function.iterate_succ_apply, pi1_val c d n (by omega), hst,
      show 1 + k = s (sigd d n) by omega, hland _ hσ, pi1_small d n hn, ZMod.val_natCast]
  have reachI : ∀ x : ZMod A, ∃ m, (pi1 L c d)^[m] ((x.val : ℕ) : ZMod L) = 0 := by
    intro x
    obtain ⟨k, hk⟩ := h x
    induction k generalizing x with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero, id] at hk
      rw [hk, ZMod.val_zero, Nat.cast_zero, Function.iterate_zero, id]
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨m, hm⟩ := ih _ hk
      refine ⟨m + s (sigd d x.val), ?_⟩
      have hr := ret x.val (ZMod.val_lt x)
      rw [ZMod.natCast_zmod_val] at hr
      rw [Function.iterate_add_apply, hr, hm]
  have reachN : ∀ n < A, ∃ m, (pi1 L c d)^[m] (n : ZMod L) = 0 := by
    intro n hn
    have hr := reachI (n : ZMod A)
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hn] at hr
  intro r
  by_cases hr : r.val < A
  · obtain ⟨m, hm⟩ := reachN r.val hr
    rw [ZMod.natCast_zmod_val] at hm
    exact ⟨m, hm⟩
  · obtain ⟨n, hn, j, hj, hz, _⟩ := back r
    have hj0 : 1 ≤ j := by
      by_contra hj0
      have hj00 : j = 0 := by omega
      rw [hj00, Nat.cast_zero, zero_mul, add_zero] at hz
      rw [hz, ZMod.val_cast_of_lt (by omega)] at hr
      exact hr hn
    obtain ⟨m, hm⟩ := reachN ((n + B) % A) (Nat.mod_lt _ hA)
    refine ⟨m + (s n - j), ?_⟩
    rw [Function.iterate_add_apply, hz, step n hn (s n - j) j hj0 (by omega),
      show j + (s n - j) = s n by omega, hland n hn, hm]

/-- L11 (inducing on `[0, A)`, Kac counting). -/
theorem induce {L A B : ℕ} (c : ZMod L) (d b₁ b₂ : ℕ) (hB : 0 < B) (hBA : B < A) (hAL : A ≤ L)
    (hd : d < A) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (e₁ : (b₁ : ZMod L) * c = (B : ZMod L)) (e₂ : (b₂ : ZMod L) * c = (B : ZMod L) - (A : ZMod L))
    (hs : (A - B) * b₁ + B * b₂ = L) (h : OneCycle (pi1 A (B : ZMod A) d)) :
    OneCycle (pi1 L c d) := by
  have hA : 0 < A := by omega
  have : NeZero L := ⟨by omega⟩
  refine transfer (B := B) c d (fun y => if y < A - B then b₁ else b₂) hA hAL hd ?_ ?_ ?_ ?_ h
  · intro y _
    split_ifs <;> omega
  · intro y hy
    by_cases h1 : y < A - B
    · rw [if_pos h1, e₁, Nat.mod_eq_of_lt (by omega), Nat.cast_add]
    · rw [if_neg h1, e₂, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub (by omega), Nat.cast_add]
      ring
  · have e := Finset.sum_range_add (fun y => if y < A - B then b₁ else b₂) (A - B) B
    rw [show A - B + B = A by omega] at e
    rw [e, Finset.sum_congr rfl (g := fun _ => b₁) (fun y hy => if_pos (Finset.mem_range.1 hy)),
      Finset.sum_congr rfl (g := fun _ => b₂) (fun y _ => if_neg (by omega))]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← hs]
  · intro z
    refine ⟨z.val / B * b₁, ?_⟩
    have h1 : ((z.val / B : ℕ) : ZMod L) * (B : ZMod L) + ((z.val % B : ℕ) : ZMod L) = z := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
    have e : z - ((z.val / B * b₁ : ℕ) : ZMod L) * c = ((z.val % B : ℕ) : ZMod L) := by
      rw [Nat.cast_mul]
      linear_combination -h1 - ((z.val / B : ℕ) : ZMod L) * e₁
    have hm := Nat.mod_lt z.val hB
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega

/-- L11 with `B = 0`: rotation by `±A` with `A ∣ L` (first return after `L / A` steps is the identity). -/
theorem induce0 {L A : ℕ} (hL : 0 < L) (c : ZMod L) (d : ℕ) (hA : 0 < A) (hAL : A ∣ L)
    (hc : c = (A : ZMod L) ∨ c = -(A : ZMod L)) (hd : d < A) (h : OneCycle (pi1 A 0 d)) :
    OneCycle (pi1 L c d) := by
  have : NeZero L := ⟨by omega⟩
  have hAL' : A ≤ L := Nat.le_of_dvd hL hAL
  have hLA : ((L / A : ℕ) : ZMod L) * (A : ZMod L) = 0 := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hAL, ZMod.natCast_self]
  refine transfer (B := 0) c d (fun _ => L / A) hA hAL' hd ?_ ?_ ?_ ?_
    (by rw [Nat.cast_zero]; exact h)
  · intro y _
    exact Nat.div_pos hAL' hA
  · intro y hy
    rw [Nat.add_zero, Nat.mod_eq_of_lt hy]
    rcases hc with rfl | rfl
    · rw [hLA, add_zero]
    · rw [mul_neg, hLA, neg_zero, add_zero]
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_div_cancel' hAL]
  · intro z
    have h1 : ((z.val / A : ℕ) : ZMod L) * (A : ZMod L) + ((z.val % A : ℕ) : ZMod L) = z := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
    have hm := Nat.mod_lt z.val hA
    have hρ : ((z.val % A : ℕ) : ZMod L).val < A := by
      rw [ZMod.val_cast_of_lt (by omega)]
      exact hm
    rcases hc with rfl | rfl
    · refine ⟨z.val / A, ?_⟩
      have e : z - ((z.val / A : ℕ) : ZMod L) * (A : ZMod L) = ((z.val % A : ℕ) : ZMod L) := by
        linear_combination -h1
      rwa [e]
    · refine ⟨(L - 1) * (z.val / A), ?_⟩
      have hL1 : ((L - 1 : ℕ) : ZMod L) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      have e : z - (((L - 1) * (z.val / A) : ℕ) : ZMod L) * (-(A : ZMod L)) =
          ((z.val % A : ℕ) : ZMod L) := by
        rw [Nat.cast_mul, hL1]
        linear_combination -h1
      rwa [e]

/-- L3, case `m = c`. -/
theorem red_c {L c d : ℕ} (hc : 0 < c) (hcL : c < L) (hd : d < c)
    (h : OneCycle (pi1 c (-((L : ℕ) : ZMod c)) d)) : OneCycle (pi1 L (c : ZMod L) d) := by
  have hL : 0 < L := by omega
  by_cases hdvd : c ∣ L
  · have h0 : (-((L : ℕ) : ZMod c)) = 0 := by
      rw [(ZMod.natCast_eq_zero_iff L c).2 hdvd, neg_zero]
    rw [h0] at h
    exact induce0 hL (c : ZMod L) d hc hdvd (Or.inl rfl) hd h
  · obtain ⟨q, r, hdm, hrc, hrdef⟩ : ∃ q r : ℕ, c * q + r = L ∧ r < c ∧
        (r : ZMod c) = ((L : ℕ) : ZMod c) :=
      ⟨L / c, L % c, Nat.div_add_mod L c, Nat.mod_lt L hc, ZMod.natCast_mod L c⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact absurd ⟨q, by omega⟩ hdvd
      · exact h0
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      · exact h0
    have hdmZ : (c : ZMod L) * (q : ZMod L) + (r : ZMod L) = 0 := by
      have h2 := congrArg (Nat.cast : ℕ → ZMod L) hdm
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] at h2
      exact h2
    have hB : ((c - r : ℕ) : ZMod c) = -((L : ℕ) : ZMod c) := by
      rw [Nat.cast_sub hrc.le, ZMod.natCast_self, zero_sub, hrdef]
    rw [← hB] at h
    refine induce (A := c) (B := c - r) (c : ZMod L) d (q + 1) q (by omega) (by omega) hcL.le hd
      (by omega) hq1 ?_ ?_ ?_ h
    · rw [Nat.cast_sub hrc.le, Nat.cast_add, Nat.cast_one]
      linear_combination hdmZ
    · rw [Nat.cast_sub hrc.le]
      linear_combination hdmZ
    · have hc' : c = r + (c - r) := by omega
      rw [show c - (c - r) = r by omega]
      calc r * (q + 1) + (c - r) * q = (r + (c - r)) * q + r := by ring
        _ = c * q + r := by rw [← hc']
        _ = L := hdm

/-- L3, case `m = L - c`. -/
theorem red_Lc {L c d : ℕ} (hc : 0 < c) (hcL : c < L) (hd : d < L - c)
    (h : OneCycle (pi1 (L - c) ((L : ℕ) : ZMod (L - c)) d)) : OneCycle (pi1 L (c : ZMod L) d) := by
  have hL : 0 < L := by omega
  have hm : 0 < L - c := by omega
  have hcm : (c : ZMod L) = -((L - c : ℕ) : ZMod L) := by
    rw [Nat.cast_sub hcL.le, ZMod.natCast_self]
    ring
  by_cases hdvd : (L - c) ∣ L
  · have h0 : ((L : ℕ) : ZMod (L - c)) = 0 := (ZMod.natCast_eq_zero_iff L (L - c)).2 hdvd
    rw [h0] at h
    exact induce0 hL (c : ZMod L) d hm hdvd (Or.inr hcm) hd h
  · obtain ⟨q, r, hdm, hrc, hrdef⟩ : ∃ q r : ℕ, (L - c) * q + r = L ∧ r < L - c ∧
        (r : ZMod (L - c)) = ((L : ℕ) : ZMod (L - c)) :=
      ⟨L / (L - c), L % (L - c), Nat.div_add_mod L (L - c), Nat.mod_lt L hm,
        ZMod.natCast_mod L (L - c)⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact absurd ⟨q, by omega⟩ hdvd
      · exact h0
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      · exact h0
    have hdmZ : ((L - c : ℕ) : ZMod L) * (q : ZMod L) + (r : ZMod L) = 0 := by
      have h2 := congrArg (Nat.cast : ℕ → ZMod L) hdm
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] at h2
      exact h2
    rw [← hrdef] at h
    refine induce (A := L - c) (B := r) (c : ZMod L) d q (q + 1) hr0 hrc (by omega) hd hq1
      (by omega) ?_ ?_ ?_ h
    · linear_combination (q : ZMod L) * hcm - hdmZ
    · rw [Nat.cast_add, Nat.cast_one]
      linear_combination ((q : ZMod L) + 1) * hcm - hdmZ
    · have hm' : L - c = r + (L - c - r) := by omega
      calc (L - c - r) * q + r * (q + 1) = (r + (L - c - r)) * q + r := by ring
        _ = (L - c) * q + r := by rw [← hm']
        _ = L := hdm

/-- L4 (mirror). -/
theorem mirror {L : ℕ} (hL : 0 < L) (c : ZMod L) {d : ℕ} (hd : d < L)
    (h : OneCycle (pi1 L (1 - c) (L - 1 - d))) : OneCycle (pi1 L c d) := by
  have : NeZero L := ⟨by omega⟩
  have hcast : ((L - 1 - d : ℕ) : ZMod L) = -1 - (d : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
    ring
  have key : ∀ x : ZMod L, pi1 L c d (-x) = -(pi1 L (1 - c) (L - 1 - d) x) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      unfold pi1
      rw [neg_zero, if_pos rfl, if_pos rfl, hcast]
      ring
    · have hnx : -x ≠ 0 := neg_ne_zero.2 hx
      have hv : (-x).val = L - x.val := by rw [ZMod.neg_val, if_neg hx]
      have hxv : 0 < x.val := ZMod.val_pos.2 hx
      have hxl : x.val < L := ZMod.val_lt x
      unfold pi1
      rw [if_neg hnx, if_neg hx, hv]
      by_cases h1 : L - x.val ≤ d
      · rw [if_pos h1, if_neg (by omega)]
        ring
      · rw [if_neg h1, if_pos (by omega)]
        ring
  have iter : ∀ k (x : ZMod L), (pi1 L c d)^[k] (-x) = -((pi1 L (1 - c) (L - 1 - d))^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, key]
  intro r
  obtain ⟨k, hk⟩ := h (-r)
  refine ⟨k, ?_⟩
  rw [← neg_neg r, iter, hk, neg_zero]

-- ==== M5a END ====

-- ==== M5b BEGIN ====

/-! Helpers of region M5b (all names start with `m5b_`). -/

theorem m5b_cast_lin {n a b k : ℕ} (h : a = b + n * k) : ((a : ℕ) : ZMod n) = (b : ZMod n) := by
  rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem m5b_neg_cast {n a c : ℕ} (k : ℕ) (h : a + c = 0 + n * k) :
    -((a : ℕ) : ZMod n) = (c : ZMod n) := by
  have h1 := m5b_cast_lin h
  push_cast at h1
  linear_combination -h1

theorem m5b_one_sub_cast {n a c : ℕ} (k : ℕ) (h : a + c = 1 + n * k) :
    (1 : ZMod n) - ((a : ℕ) : ZMod n) = (c : ZMod n) := by
  have h1 := m5b_cast_lin h
  push_cast at h1
  linear_combination -h1

theorem m5b_gcd_add_eq {a b n : ℕ} (h : a + b = n) : Nat.gcd a n = Nat.gcd b n := by
  subst h
  rw [Nat.gcd_self_add_right, Nat.gcd_add_self_right, Nat.gcd_comm]

theorem m5b_gcd_sub_mod {c L : ℕ} (hc : 0 < c) : Nat.gcd (c - L % c) c = Nat.gcd c L := by
  have h := Nat.mod_lt L hc
  rw [m5b_gcd_add_eq (a := c - L % c) (b := L % c) (n := c) (by omega), Nat.gcd_rec c L]

theorem m5b_neg_cast_mod {c L : ℕ} (hc : 0 < c) :
    -((L : ℕ) : ZMod c) = ((c - L % c : ℕ) : ZMod c) := by
  apply m5b_neg_cast (L / c + 1)
  have h1 := Nat.div_add_mod L c
  have h2 := Nat.mod_lt L hc
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem m5b_pi1_le {L d n : ℕ} (c : ZMod L) (h0 : 0 < n) (hL : n < L) (hd : n ≤ d) :
    pi1 L c d (n : ZMod L) = (n : ZMod L) + c - 1 := by
  have hne : ((n : ℕ) : ZMod L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod L) L]
    exact Nat.not_dvd_of_pos_of_lt h0 hL
  unfold pi1
  rw [if_neg hne, ZMod.val_cast_of_lt hL, if_pos hd]

theorem m5b_reach_down {L : ℕ} (f : ZMod L → ZMod L)
    (hf : ∀ n : ℕ, 0 < n → n < L → f (n : ZMod L) = ((n - 1 : ℕ) : ZMod L)) :
    ∀ n : ℕ, n < L → f^[n] (n : ZMod L) = 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply, hf (n + 1) (by omega) h, Nat.add_sub_cancel]
    exact ih (by omega)

theorem m5b_reach_up {L : ℕ} (f : ZMod L → ZMod L)
    (hf : ∀ n : ℕ, 0 < n → n < L → f (n : ZMod L) = ((n + 1 : ℕ) : ZMod L)) :
    ∀ m n : ℕ, 0 < n → n + m = L → f^[m] (n : ZMod L) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n _ h
    have hn : n = L := by omega
    subst hn
    simp
  | succ m ih =>
    intro n h0 h
    rw [Function.iterate_succ_apply, hf n h0 (by omega)]
    exact ih (n + 1) (by omega) (by omega)

theorem m5b_onecycle_of_nat {L : ℕ} (hL : 0 < L) (f : ZMod L → ZMod L)
    (h : ∀ n : ℕ, n < L → ∃ k, f^[k] (n : ZMod L) = 0) : OneCycle f := by
  have : NeZero L := ⟨by omega⟩
  intro r
  obtain ⟨k, hk⟩ := h r.val (ZMod.val_lt r)
  rw [ZMod.natCast_zmod_val] at hk
  exact ⟨k, hk⟩

theorem m5b_onecycle_one {n : ℕ} (hn : n = 1) (f : ZMod n → ZMod n) : OneCycle f := by
  subst hn
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  intro r
  exact ⟨0, Subsingleton.elim _ _⟩

/-- `π_{0,L-1} = σ_{L-1}` is one cycle. -/
theorem base0 {L : ℕ} (hL : 0 < L) : OneCycle (pi1 L 0 (L - 1)) := by
  apply m5b_onecycle_of_nat hL
  intro n hn
  refine ⟨n, m5b_reach_down _ ?_ n hn⟩
  intro m h0 hm
  rw [m5b_pi1_le _ h0 hm (by omega), add_zero, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

theorem m5b_bottom_aux : ∀ L c : ℕ, 0 < c → c < L →
    OneCycle (pi1 L (c : ZMod L) (Nat.gcd c L - 1)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c hc hcL
    have hg1 : 1 ≤ Nat.gcd c L := Nat.gcd_pos_of_pos_left _ hc
    have hgc : Nat.gcd c L ≤ c := Nat.gcd_le_left _ hc
    refine red_c (L := L) (c := c) (d := Nat.gcd c L - 1) hc hcL (by omega) ?_
    rw [m5b_neg_cast_mod hc]
    by_cases hdvd : c ∣ L
    · have hm : L % c = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hm, Nat.sub_zero, ZMod.natCast_self, Nat.gcd_eq_left hdvd]
      exact base0 hc
    · have hm : 0 < L % c := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
      have hlt := Nat.mod_lt L hc
      have h := ih c hcL (c - L % c) (by omega) (by omega)
      rwa [m5b_gcd_sub_mod hc] at h

/-- L5 at `d = h - 1`. -/
theorem bottom {L c : ℕ} (hc : 0 < c) (hcL : c < L) :
    OneCycle (pi1 L (c : ZMod L) (Nat.gcd c L - 1)) :=
  m5b_bottom_aux L c hc hcL

theorem m5b_rot2_aux : ∀ L e : ℕ, 3 ≤ L → e < L → e % 2 = (L - 1) % 2 →
    OneCycle (pi1 L 2 e) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro e hL he hp
    by_cases hlast : e = L - 1
    · subst hlast
      apply m5b_onecycle_of_nat (by omega)
      intro n hn
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact ⟨0, by simp⟩
      · refine ⟨L - n, m5b_reach_up _ ?_ (L - n) n h0 (by omega)⟩
        intro m h0' hm
        rw [m5b_pi1_le _ h0' hm (by omega)]
        push_cast
        ring
    · have hcast2 : ((2 : ℕ) : ZMod L) = 2 := by norm_num
      rw [← hcast2]
      refine red_Lc (L := L) (c := 2) (d := e) (by norm_num) (by omega) (by omega) ?_
      by_cases h5 : 5 ≤ L
      · have hc : ((L : ℕ) : ZMod (L - 2)) = 2 := by
          rw [m5b_cast_lin (n := L - 2) (a := L) (b := 2) (k := 1) (by omega)]
          norm_num
        rw [hc]
        exact ih (L - 2) (by omega) e (by omega) (by omega) (by omega)
      · by_cases h4 : L = 4
        · subst h4
          have he1 : e = 1 := by omega
          subst he1
          have h0 : ((4 : ℕ) : ZMod (4 - 2)) = 0 := by
            rw [m5b_cast_lin (n := 4 - 2) (a := 4) (b := 0) (k := 2) (by norm_num), Nat.cast_zero]
          rw [h0]
          exact base0 (L := 2) (by norm_num)
        · exact m5b_onecycle_one (by omega) _

/-- L6, the one-cycle direction. -/
theorem rot2 {L e : ℕ} (hL : 3 ≤ L) (he : e < L) (hp : e % 2 = (L - 1) % 2) :
    OneCycle (pi1 L 2 e) :=
  m5b_rot2_aux L e hL he hp

theorem m5b_hstring_aux : ∀ L c d : ℕ, 0 < c → c < L → 2 ≤ Nat.gcd c L → Nat.gcd c L ≤ d →
    d < 2 * Nat.gcd c L → d % 2 = (Nat.gcd c L - 1) % 2 → OneCycle (pi1 L (c : ZMod L) d) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c d hc hcL h2 hd1 hd2 hp
    by_cases hdvd : c ∣ L
    · rw [Nat.gcd_eq_left hdvd] at h2 hd1 hd2 hp
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k <;> omega
      by_cases hk3 : 3 ≤ k
      · have h3c : c * 3 ≤ L := by rw [hk]; exact Nat.mul_le_mul_left c hk3
        refine red_Lc (L := L) (c := c) (d := d) hc hcL (by omega) ?_
        rw [m5b_cast_lin (n := L - c) (a := L) (b := c) (k := 1) (by omega)]
        have hdv : c ∣ L - c := ⟨k - 1, by rw [Nat.mul_sub_one, ← hk]⟩
        have hg : Nat.gcd c (L - c) = c := Nat.gcd_eq_left hdv
        exact ih (L - c) (by omega) c d hc (by omega) (by rw [hg]; omega) (by rw [hg]; omega)
          (by rw [hg]; omega) (by rw [hg]; omega)
      · have hL2 : L = 2 * c := by
          have hk' : k = 2 := by omega
          rw [hk, hk', Nat.mul_comm]
        refine mirror (L := L) (by omega) _ (show d < L by omega) ?_
        rw [m5b_one_sub_cast (n := L) (a := c) (c := c + 1) 1 (by omega)]
        refine red_c (L := L) (c := c + 1) (d := L - 1 - d) (by omega) (by omega) (by omega) ?_
        rw [m5b_neg_cast (n := c + 1) (a := L) (c := 2) 2 (by omega)]
        have h := rot2 (L := c + 1) (e := L - 1 - d) (by omega) (by omega) (by omega)
        rwa [show ((2 : ℕ) : ZMod (c + 1)) = 2 by norm_num]
    · have hm : 0 < L % c := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
      have hlt := Nat.mod_lt L hc
      have hne : Nat.gcd c L ≠ c := fun h => hdvd (h ▸ Nat.gcd_dvd_right c L)
      have h2c : 2 * Nat.gcd c L ≤ c := by
        obtain ⟨m, hm'⟩ := Nat.gcd_dvd_left c L
        have hm2 : 2 ≤ m := by
          rcases m with _ | _ | m <;> omega
        calc 2 * Nat.gcd c L = Nat.gcd c L * 2 := Nat.mul_comm _ _
          _ ≤ Nat.gcd c L * m := Nat.mul_le_mul_left _ hm2
          _ = c := hm'.symm
      refine red_c (L := L) (c := c) (d := d) hc hcL (by omega) ?_
      rw [m5b_neg_cast_mod hc]
      have hg := m5b_gcd_sub_mod (L := L) hc
      exact ih c hcL (c - L % c) d (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega)
        (by rw [hg]; omega) (by rw [hg]; omega)

/-- L7 (the `h`-string), the one-cycle direction. -/
theorem hstring {L c d : ℕ} (hc : 0 < c) (hcL : c < L) (h2 : 2 ≤ Nat.gcd c L)
    (hd1 : Nat.gcd c L ≤ d) (hd2 : d < 2 * Nat.gcd c L) (hp : d % 2 = (Nat.gcd c L - 1) % 2) :
    OneCycle (pi1 L (c : ZMod L) d) :=
  m5b_hstring_aux L c d hc hcL h2 hd1 hd2 hp

/-- L5 and L7 together: the whole `h`-string `{h-1, h+1, ...}` of `G(L, c)`. -/
theorem m5b_string_mem {L c d : ℕ} (hc : 0 < c) (hcL : c < L) (hd1 : Nat.gcd c L ≤ d + 1)
    (hd2 : d < 2 * Nat.gcd c L) (hp : d % 2 = (Nat.gcd c L - 1) % 2) :
    OneCycle (pi1 L (c : ZMod L) d) := by
  have hg1 : 1 ≤ Nat.gcd c L := Nat.gcd_pos_of_pos_left _ hc
  by_cases h : d = Nat.gcd c L - 1
  · rw [h]
    exact bottom hc hcL
  · exact hstring hc hcL (by omega) (by omega) hd2 hp

/-- L10 (terminal configuration), `B = Y + q`, `A = 2B - X`. -/
theorem terminal {X Y q : ℕ} (hX : 3 ≤ X) (hY : 2 * X - 1 ≤ Y) (hq : q ≤ X) :
    OneCycle (pi1 (2 * (Y + q) - X) ((Y + q : ℕ) : ZMod (2 * (Y + q) - X))
      (Y + q + Nat.gcd (X - 1) (Y + q) - 2)) := by
  have _hq := hq
  have hB : 2 * X - 1 ≤ Y + q := by omega
  generalize Y + q = B at hB ⊢
  have hh1 : 1 ≤ Nat.gcd (X - 1) B := Nat.gcd_pos_of_pos_left _ (by omega)
  have hh2 : Nat.gcd (X - 1) B ≤ X - 1 := Nat.gcd_le_left _ (by omega)
  have hgB : Nat.gcd (B + 1 - X) B = Nat.gcd (X - 1) B := m5b_gcd_add_eq (by omega)
  have hgB1 : Nat.gcd (X - 1) (B + 1 - X) = Nat.gcd (X - 1) B := by
    have hBs : B = (B + 1 - X) + (X - 1) := by omega
    conv_rhs => rw [hBs]
    rw [Nat.gcd_add_self_right]
  generalize Nat.gcd (X - 1) B = h at hh1 hh2 hgB hgB1 ⊢
  generalize hA : 2 * B - X = A
  by_cases h1 : h = 1
  · subst h1
    refine red_c (L := A) (c := B) (d := B + 1 - 2) (by omega) (by omega) (by omega) ?_
    rw [m5b_neg_cast (n := B) (a := A) (c := X) 2 (by omega)]
    refine mirror (L := B) (by omega) _ (show B + 1 - 2 < B by omega) ?_
    rw [m5b_one_sub_cast (n := B) (a := X) (c := B + 1 - X) 1 (by omega),
      show B - 1 - (B + 1 - 2) = Nat.gcd (B + 1 - X) B - 1 by rw [hgB]; omega]
    exact bottom (by omega) (by omega)
  · refine mirror (L := A) (by omega) _ (show B + h - 2 < A by omega) ?_
    rw [m5b_one_sub_cast (n := A) (a := B) (c := B + 1 - X) 1 (by omega)]
    refine red_c (L := A) (c := B + 1 - X) (d := A - 1 - (B + h - 2)) (by omega) (by omega)
      (by omega) ?_
    rw [m5b_neg_cast (n := B + 1 - X) (a := A) (c := B + 1 - X - (X - 2)) 3 (by omega)]
    refine mirror (L := B + 1 - X) (by omega) _ (show A - 1 - (B + h - 2) < B + 1 - X by omega) ?_
    rw [m5b_one_sub_cast (n := B + 1 - X) (a := B + 1 - X - (X - 2)) (c := X - 1) 1 (by omega),
      show B + 1 - X - 1 - (A - 1 - (B + h - 2)) = Nat.gcd (X - 1) (B + 1 - X) - 1 by
        rw [hgB1]; omega]
    exact bottom (by omega) (by omega)

/-- The reformulated core (★) of core_proof.md section 2, for every admissible `κ`. -/
def Star (X Y : ℕ) : Prop :=
  ∀ κ : ℕ, IsKappa X Y κ → ∃ t d e : ℕ, t < Nat.gcd X Y ∧ d < Nat.lcm X Y ∧ e < Nat.lcm X Y ∧
    d ≤ e + 1 ∧ e ≤ d + 1 ∧
    OneCycle (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d) ∧
    OneCycle (pi1 (Nat.lcm X Y) (((Nat.gcd X Y : ℕ) : ZMod (Nat.lcm X Y)) -
      (κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) e)

theorem kappa_exists {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) : ∃ κ : ℕ, IsKappa X Y κ := by
  have _hX := hX
  have _hY := hY
  have hc : Nat.gcd X Y ≡ 0 [MOD Nat.gcd X Y] := Nat.modEq_zero_iff_dvd.2 dvd_rfl
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' hc
  refine ⟨k, ?_⟩
  unfold IsKappa
  constructor
  · exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hk1
  · exact (CharP.cast_eq_zero_iff (ZMod Y) Y k).2 (Nat.modEq_zero_iff_dvd.1 hk2)

theorem kappa_gcd {X Y κ : ℕ} (hX : 0 < X) (hY : 0 < Y) (hκ : IsKappa X Y κ) :
    Nat.gcd (κ % Nat.lcm X Y) (Nat.lcm X Y) = Y := by
  have _hY := hY
  unfold IsKappa at hκ
  obtain ⟨h1, h2⟩ := hκ
  have hg0 : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left X Y
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right X Y
  have hL : Nat.lcm X Y = x * Y := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [Nat.gcd_mul_lcm]
    conv_lhs => rw [hx]
    ring
  obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod Y) Y κ).1 h2
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd).1 hmod
  have hcop : Nat.Coprime x k := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨m, y, ?_⟩
    have hg' : ((Nat.gcd X Y : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    apply mul_left_cancel₀ hg'
    have hx' : (X : ℤ) = (Nat.gcd X Y : ℤ) * x := by exact_mod_cast hx
    have hy' : (Y : ℤ) = (Nat.gcd X Y : ℤ) * y := by exact_mod_cast hy
    have hk' : (κ : ℤ) = (Y : ℤ) * k := by exact_mod_cast hk
    rw [hk', hy', hx'] at hm
    linear_combination -hm
  rw [← Nat.gcd_rec, hL, hk, Nat.mul_comm x Y, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]

theorem m5b_castmod {a L n : ℕ} (h : n ∣ L) : ((a % L : ℕ) : ZMod n) = (a : ZMod n) := by
  obtain ⟨k, hk⟩ := h
  conv_rhs => rw [← Nat.mod_add_div a L]
  rw [Nat.cast_add, Nat.cast_mul, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
    add_zero]

/-- `κ̂ = g - κ (mod L)` as a natural number. -/
def m5b_khat (X Y κ : ℕ) : ℕ := Nat.gcd X Y + (Nat.lcm X Y - κ % Nat.lcm X Y)

theorem m5b_khat_cast {X Y κ : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    ((m5b_khat X Y κ : ℕ) : ZMod (Nat.lcm X Y)) =
      ((Nat.gcd X Y : ℕ) : ZMod (Nat.lcm X Y)) - (κ : ZMod (Nat.lcm X Y)) := by
  have hle : κ % Nat.lcm X Y ≤ Nat.lcm X Y := (Nat.mod_lt _ (Nat.lcm_pos hX hY)).le
  unfold m5b_khat
  rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem m5b_khat_kappa {X Y κ : ℕ} (hX : 0 < X) (hY : 0 < Y) (hκ : IsKappa X Y κ) :
    IsKappa Y X (m5b_khat X Y κ) := by
  unfold IsKappa at hκ ⊢
  obtain ⟨h1, h2⟩ := hκ
  have hle : κ % Nat.lcm X Y ≤ Nat.lcm X Y := (Nat.mod_lt _ (Nat.lcm_pos hX hY)).le
  unfold m5b_khat
  constructor
  · rw [Nat.cast_add, Nat.cast_sub hle, m5b_castmod (Nat.dvd_lcm_right X Y), h2,
      (CharP.cast_eq_zero_iff (ZMod Y) Y _).2 (Nat.dvd_lcm_right X Y), Nat.gcd_comm Y X]
    ring
  · rw [Nat.cast_add, Nat.cast_sub hle, m5b_castmod (Nat.dvd_lcm_left X Y), h1,
      (CharP.cast_eq_zero_iff (ZMod X) X _).2 (Nat.dvd_lcm_left X Y)]
    ring

theorem m5b_kappa_string {X Y κ d : ℕ} (hX : 0 < X) (hY : 0 < Y) (hnd : ¬ X ∣ Y)
    (hκ : IsKappa X Y κ) (hd1 : Y ≤ d + 1) (hd2 : d < 2 * Y) (hp : d % 2 = (Y - 1) % 2) :
    OneCycle (pi1 (Nat.lcm X Y) (κ : ZMod (Nat.lcm X Y)) d) := by
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos hX hY
  have hg := kappa_gcd hX hY hκ
  have hc0 : 0 < κ % Nat.lcm X Y := by
    rcases Nat.eq_zero_or_pos (κ % Nat.lcm X Y) with h | h
    · rw [h, Nat.gcd_zero_left] at hg
      exact absurd (hg ▸ Nat.dvd_lcm_left X Y) hnd
    · exact h
  have h := m5b_string_mem (d := d) hc0 (Nat.mod_lt _ hL) (by rw [hg]; omega) (by rw [hg]; omega)
    (by rw [hg]; omega)
  rwa [ZMod.natCast_mod] at h

theorem m5b_khat_string {X Y κ d : ℕ} (hX : 0 < X) (hY : 0 < Y) (hnd : ¬ Y ∣ X)
    (hκ : IsKappa X Y κ) (hd1 : X ≤ d + 1) (hd2 : d < 2 * X) (hp : d % 2 = (X - 1) % 2) :
    OneCycle (pi1 (Nat.lcm X Y) (((Nat.gcd X Y : ℕ) : ZMod (Nat.lcm X Y)) -
      (κ : ZMod (Nat.lcm X Y))) d) := by
  have h := m5b_kappa_string hY hX hnd (m5b_khat_kappa hX hY hκ) hd1 hd2 hp
  rw [Nat.lcm_comm Y X, m5b_khat_cast hX hY] at h
  exact h

theorem m5b_two_mul_le_lcm {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (hnd : ¬ X ∣ Y) :
    2 * Y ≤ Nat.lcm X Y := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_right X Y
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos hX hY
  rcases k with _ | _ | k
  · omega
  · exfalso
    exact hnd (Nat.dvd_trans (Nat.dvd_lcm_left X Y) ⟨1, by rw [hk]; ring⟩)
  · rw [hk]
    ring_nf
    omega

theorem m5b_glue {X Y L : ℕ} (hL : Nat.lcm X Y = L) (z : ℤ)
    (h1 : (z : ZMod X) = 0) (h2 : (z : ZMod Y) = 0) : (z : ZMod L) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h1 h2 ⊢
  rw [← hL]
  exact Nat.lcm_dvd h1 h2

theorem star_symm {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (h : Star Y X) : Star X Y := by
  unfold Star at h ⊢
  intro κ hκ
  obtain ⟨t, d, e, ht, hd, he, h1, h2, h3, h4⟩ := h (m5b_khat X Y κ) (m5b_khat_kappa hX hY hκ)
  rw [Nat.gcd_comm Y X] at ht h4
  rw [Nat.lcm_comm Y X] at hd he h3 h4
  rw [m5b_khat_cast hX hY] at h3 h4
  refine ⟨t, e, d, ht, he, hd, h2, h1, ?_, h3⟩
  rwa [sub_sub_cancel] at h4

theorem m5b_neg_one_even {Y d : ℕ} (hY : 2 ≤ Y) (hd : d < Y) (he : d % 2 = 0) :
    OneCycle (pi1 Y (-1) d) := by
  refine mirror (L := Y) (by omega) _ hd ?_
  rw [sub_neg_eq_add, one_add_one_eq_two]
  by_cases h3 : 3 ≤ Y
  · exact rot2 h3 (by omega) (by omega)
  · have hY2 : Y = 2 := by omega
    subst hY2
    have hd0 : d = 0 := by omega
    subst hd0
    have h0 : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
    rw [h0]
    exact base0 (L := 2) (by norm_num)

theorem star_dvd {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (h : X ∣ Y) : Star X Y := by
  have hg : Nat.gcd X Y = X := Nat.gcd_eq_left h
  have hL : Nat.lcm X Y = Y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < X by omega)
    have h' := Nat.gcd_mul_lcm X Y
    rw [hg] at h'
    exact h'
  have hXY : X ≤ Y := Nat.le_of_dvd (by omega) h
  have hh1 : 1 ≤ Nat.gcd (X - 1) Y := Nat.gcd_pos_of_pos_left _ (by omega)
  have hh2 : Nat.gcd (X - 1) Y ≤ X - 1 := Nat.gcd_le_left _ (by omega)
  unfold Star
  intro κ hκ
  unfold IsKappa at hκ
  obtain ⟨-, h2⟩ := hκ
  rw [hL, hg]
  rw [h2]
  refine ⟨1, Nat.gcd (X - 1) Y - 1 - (Nat.gcd (X - 1) Y - 1) % 2, Nat.gcd (X - 1) Y - 1,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [Nat.cast_one, zero_sub]
    exact m5b_neg_one_even hY (by omega) (by omega)
  · have hc : ((X : ℕ) : ZMod Y) - 0 - ((1 : ℕ) : ZMod Y) = ((X - 1 : ℕ) : ZMod Y) := by
      rw [Nat.cast_sub (by omega : 1 ≤ X)]
      ring
    rw [hc]
    exact bottom (by omega) (by omega)

theorem star_str {X Y : ℕ} (hX : 2 ≤ X) (hXY : X < Y) (hnd : ¬ X ∣ Y)
    (h : Y ≤ 2 * X ∨ (Y = 2 * X + 1 ∧ X % 2 = 0)) : Star X Y := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hnd' : ¬ Y ∣ X := fun hd => absurd (Nat.le_of_dvd hX0 hd) (by omega)
  have hL2 := m5b_two_mul_le_lcm hX0 hY0 hnd
  unfold Star
  intro κ hκ
  refine ⟨0, Y - 1, if (Y - 1) % 2 = (X - 1) % 2 then Y - 1 else Y - 2,
    Nat.gcd_pos_of_pos_left _ hX0, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · rw [Nat.cast_zero, sub_zero]
    exact m5b_kappa_string hX0 hY0 hnd hκ (by omega) (by omega) (by omega)
  · rw [Nat.cast_zero, sub_zero]
    apply m5b_khat_string hX0 hY0 hnd' hκ <;> split_ifs <;> omega

/-- N1 of core_proof.md section 5. -/
theorem n1 {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 * X + 1 ≤ Y) (hnd : ¬ X ∣ Y) (κ : ℕ)
    (hκ : IsKappa X Y κ) : ∃ e : ℕ, Y - 1 ≤ e ∧ e ≤ 2 * Y - 1 ∧
      OneCycle (pi1 (Nat.lcm X Y) (((Nat.gcd X Y : ℕ) : ZMod (Nat.lcm X Y)) -
        (κ : ZMod (Nat.lcm X Y))) e) := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hks := m5b_kappa_string hX0 hY0 hnd hκ (d := Y - 1) (by omega) (by omega) (by omega)
  unfold IsKappa at hκ
  obtain ⟨hκX, hκY⟩ := hκ
  have hL0 : 0 < Nat.lcm X Y := Nat.lcm_pos hX0 hY0
  have hg0 : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX0
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left X Y
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right X Y
  have hLx : Nat.lcm X Y = x * Y := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [Nat.gcd_mul_lcm]
    conv_lhs => rw [hx]
    ring
  have hxd : X / Nat.gcd X Y = x :=
    Nat.div_eq_of_eq_mul_left hg0 (by rw [Nat.mul_comm]; exact hx)
  have hyd : Y / Nat.gcd X Y = y :=
    Nat.div_eq_of_eq_mul_left hg0 (by rw [Nat.mul_comm]; exact hy)
  have hcop : Nat.Coprime x y := by
    rw [← hxd, ← hyd]
    exact Nat.coprime_div_gcd_div_gcd hg0
  generalize Nat.gcd X Y = g at hx hy hg0 hκX ⊢
  generalize hLd : Nat.lcm X Y = L at hks hLx hL0 ⊢
  have hx2 : 2 ≤ x := by
    rcases x with _ | _ | x
    · omega
    · exfalso
      apply hnd
      exact ⟨y, by rw [hy, hx]; ring⟩
    · omega
  by_cases hX2 : X = 2
  · have hg1 : g = 1 := by
      have h1 : g * 2 ≤ g * x := Nat.mul_le_mul_left g hx2
      rw [← hx] at h1
      omega
    subst hg1
    have hxx : x = 2 := by omega
    rw [hxx] at hLx
    refine ⟨Y, by omega, by omega, ?_⟩
    refine mirror (L := L) hL0 _ (show Y < L by omega) ?_
    rw [Nat.cast_one, sub_sub_cancel, show L - 1 - Y = Y - 1 by omega]
    exact hks
  · have hX3 : 3 ≤ X := by omega
    have hymod : 0 < y % x := by
      rcases Nat.eq_zero_or_pos (y % x) with h | h
      · exfalso
        have h3 : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h)
        rw [hcop.gcd_eq_one] at h3
        have h4 := Nat.le_of_dvd one_pos h3
        omega
      · exact h
    have hylt : y % x < x := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod y x
    generalize y / x = Q at hdiv
    generalize y % x = R at hymod hylt hdiv
    obtain ⟨b, hb⟩ : ∃ b, b + R = x := ⟨x - R, by omega⟩
    have hq1 : g * b + g ≤ X := by
      have h1 : g * (b + 1) ≤ g * x := Nat.mul_le_mul_left g (by omega)
      rw [Nat.mul_add, Nat.mul_one, ← hx] at h1
      exact h1
    have hBX : Y + g * b = X * (Q + 1) := by
      rw [hy, hx, ← hdiv, ← hb]
      ring
    have hXbR : X = g * b + g * R := by
      rw [hx, ← hb]
      ring
    have hy1 : 1 ≤ y := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hgY : g ≤ Y := by
      rw [hy]
      exact Nat.le_mul_of_pos_right g hy1
    have hh1 : 0 < Nat.gcd (X - 1) (Y + g * b) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hh2 : Nat.gcd (X - 1) (Y + g * b) ≤ X - 1 := Nat.gcd_le_left _ (by omega)
    have hterm := terminal (X := X) (Y := Y) (q := g * b) hX3 (by omega) (by omega)
    have e₁ : ((b : ℕ) : ZMod L) * (((g : ℕ) : ZMod L) - (κ : ZMod L)) =
        ((Y + g * b : ℕ) : ZMod L) := by
      rw [← sub_eq_zero]
      have hz := m5b_glue hLd ((b : ℤ) * ((g : ℤ) - (κ : ℤ)) - ((Y : ℤ) + (g : ℤ) * (b : ℤ)))
        ?_ ?_
      · push_cast at hz ⊢
        linear_combination hz
      · push_cast
        have c1 := congrArg (Nat.cast : ℕ → ZMod X) hBX
        push_cast at c1
        rw [ZMod.natCast_self, zero_mul] at c1
        rw [hκX]
        linear_combination -c1
      · push_cast
        rw [hκY, ZMod.natCast_self]
        ring
    have e₂ : ((R : ℕ) : ZMod L) * (((g : ℕ) : ZMod L) - (κ : ZMod L)) =
        ((Y + g * b : ℕ) : ZMod L) - ((2 * (Y + g * b) - X : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega : X ≤ 2 * (Y + g * b))]
      have hz := m5b_glue hLd
        ((R : ℤ) * ((g : ℤ) - (κ : ℤ)) - ((X : ℤ) - ((Y : ℤ) + (g : ℤ) * (b : ℤ)))) ?_ ?_
      · push_cast at hz ⊢
        linear_combination hz
      · push_cast
        have c1 := congrArg (Nat.cast : ℕ → ZMod X) hBX
        push_cast at c1
        rw [ZMod.natCast_self, zero_mul] at c1
        rw [hκX, ZMod.natCast_self]
        linear_combination c1
      · push_cast
        have c2 := congrArg (Nat.cast : ℕ → ZMod Y) hx
        have c3 := congrArg (Nat.cast : ℕ → ZMod Y) hb
        push_cast at c2 c3
        rw [hκY, ZMod.natCast_self]
        linear_combination -c2 + ((g : ℕ) : ZMod Y) * c3
    have hs : (2 * (Y + g * b) - X - (Y + g * b)) * b + (Y + g * b) * R = L := by
      have e3 : 2 * (Y + g * b) - X - (Y + g * b) = Y - g * R := by omega
      rw [e3, hLx, ← hb]
      obtain ⟨u, hu⟩ : ∃ u, Y = u + g * R := ⟨Y - g * R, by omega⟩
      rw [hu, Nat.add_sub_cancel]
      ring
    have hAL : 2 * (Y + g * b) - X ≤ L := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have h1 : g * b' ≤ Y * b' := Nat.mul_le_mul_right b' hgY
      have h2 : L = b' * Y + R' * Y + 2 * Y := by
        rw [hLx, ← hb]
        ring
      have h3 : X = g * b' + g * R' + 2 * g := by
        rw [hXbR]
        ring
      have h4 : g * (b' + 1) = g * b' + g := by ring
      have h5 : Y * b' = b' * Y := Nat.mul_comm _ _
      rw [h4]
      omega
    refine ⟨Y + g * b + Nat.gcd (X - 1) (Y + g * b) - 2, by omega, by omega, ?_⟩
    exact induce (L := L) (A := 2 * (Y + g * b) - X) (B := Y + g * b)
      (((g : ℕ) : ZMod L) - (κ : ZMod L)) (Y + g * b + Nat.gcd (X - 1) (Y + g * b) - 2) b R
      (by omega) (by omega) hAL (by omega) (by omega) (by omega) e₁ e₂ hs hterm

theorem star_n1 {X Y : ℕ} (hX : 2 ≤ X) (hnd : ¬ X ∣ Y) (hY : 2 * X + 1 ≤ Y) : Star X Y := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hL2 := m5b_two_mul_le_lcm hX0 hY0 hnd
  unfold Star
  intro κ hκ
  obtain ⟨e, he1, he2, he⟩ := n1 hX hY hnd κ hκ
  refine ⟨0, if e % 2 = (Y - 1) % 2 then e else e - 1, e, Nat.gcd_pos_of_pos_left _ hX0, ?_,
    by omega, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · rw [Nat.cast_zero, sub_zero]
    apply m5b_kappa_string hX0 hY0 hnd hκ <;> split_ifs <;> omega
  · rw [Nat.cast_zero, sub_zero]
    exact he

theorem m5b_star_le {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (hXY : X ≤ Y) : Star X Y := by
  by_cases hd : X ∣ Y
  · exact star_dvd hX hY hd
  · have hlt : X < Y := lt_of_le_of_ne hXY (fun h => hd (by rw [h]))
    by_cases hs : Y ≤ 2 * X ∨ (Y = 2 * X + 1 ∧ X % 2 = 0)
    · exact star_str hX hlt hd hs
    · exact star_n1 hX hd (by omega)

theorem star_all {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) : Star X Y := by
  rcases le_total X Y with h | h
  · exact m5b_star_le hX hY h
  · exact star_symm (by omega) (by omega) (m5b_star_le hY hX h)

-- ==== M5b END ====

end M5

/-- CORE (litproof.md 4.6, core_proof.md section 6), in the shape consumed by `thm44`. -/
theorem core (X Y : ℕ) (hX : 2 ≤ X) (hY : 2 ≤ Y) :
    ∃ κ : ℕ, IsKappa X Y κ ∧ ∃ t t' d d' : ℕ,
      t < Nat.gcd X Y ∧ t' < Nat.gcd X Y ∧ d < Nat.lcm X Y ∧ d' < Nat.lcm X Y ∧
      X * Y ≤ (t * Nat.lcm X Y + d) + (t' * Nat.lcm X Y + d') + 2 ∧
      (t * Nat.lcm X Y + d) + (t' * Nat.lcm X Y + d') ≤ X * Y ∧
      OneCycle (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d) ∧
      OneCycle (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t' : ZMod (Nat.lcm X Y))) d') := by
  obtain ⟨κ, hκ⟩ := M5.kappa_exists (by omega : 0 < X) (by omega : 0 < Y)
  obtain ⟨t, d, e, ht, hd, he, h1, h2, c1, c2⟩ := M5.star_all hX hY κ hκ
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos (by omega) (by omega)
  have hN : Nat.gcd X Y * Nat.lcm X Y = X * Y := Nat.gcd_mul_lcm X Y
  have key : t * Nat.lcm X Y + (Nat.gcd X Y - 1 - t) * Nat.lcm X Y + Nat.lcm X Y = X * Y := by
    rw [← hN, ← Nat.add_mul, ← Nat.add_one_mul]
    congr 1
    omega
  refine ⟨κ, hκ, t, Nat.gcd X Y - 1 - t, d, Nat.lcm X Y - 1 - e, ht, by omega, hd, by omega,
    ?_, ?_, c1, ?_⟩
  · generalize t * Nat.lcm X Y = A at key ⊢
    generalize (Nat.gcd X Y - 1 - t) * Nat.lcm X Y = B at key ⊢
    omega
  · generalize t * Nat.lcm X Y = A at key ⊢
    generalize (Nat.gcd X Y - 1 - t) * Nat.lcm X Y = B at key ⊢
    omega
  · refine M5.mirror hL _ (by omega) ?_
    have e1 : Nat.lcm X Y - 1 - (Nat.lcm X Y - 1 - e) = e := by omega
    have e2 : (1 : ZMod (Nat.lcm X Y)) - ((κ : ZMod (Nat.lcm X Y)) -
        ((Nat.gcd X Y - 1 - t : ℕ) : ZMod (Nat.lcm X Y))) =
        ((Nat.gcd X Y : ℕ) : ZMod (Nat.lcm X Y)) - (κ : ZMod (Nat.lcm X Y)) -
          (t : ZMod (Nat.lcm X Y)) := by
      rw [Nat.cast_sub (by omega : t ≤ Nat.gcd X Y - 1), Nat.cast_sub (by omega : 1 ≤ Nat.gcd X Y)]
      push_cast
      ring
    rw [e1, e2]
    exact c2
-- ==== M5 END ====

-- ==== M4b BEGIN ====
/-- `a = (1,0)` for `false`, `b = (0,1)` for `true`. -/
def stp {X Y : ℕ} (β : Bool) : ZMod X × ZMod Y := if β then (0, 1) else (1, 0)

/-- A labelling of `C_X □ C_Y`: every vertex `v ≠ τ` travels by `stp (lab v)`; `lab τ` is ignored. -/
structure QP (X Y : ℕ) where
  τ : ZMod X × ZMod Y
  lab : ZMod X × ZMod Y → Bool

/-- Successor along the labelling. -/
def QP.nx {X Y : ℕ} (q : QP X Y) (v : ZMod X × ZMod Y) : ZMod X × ZMod Y := v + stp (q.lab v)

/-- Spanning quasi-path: in-degree at most one (the out-degree condition is built in). -/
def QP.Inj {X Y : ℕ} (q : QP X Y) : Prop :=
  ∀ u v : ZMod X × ZMod Y, u ≠ q.τ → v ≠ q.τ → q.nx u = q.nx v → u = v

/-- `δ_b`: number of vertices `v ≠ τ` travelling by `b`. -/
noncomputable def QP.nB {X Y : ℕ} (q : QP X Y) : ℕ :=
  Nat.card {v : ZMod X × ZMod Y // v ≠ q.τ ∧ q.lab v = true}

/-- The path `P` runs along the labelling `q` (it then ends at `q.τ`). -/
def Follows {X Y : ℕ} (q : QP X Y) (P : Fin (X * Y) ≃ ZMod X × ZMod Y) : Prop :=
  ∀ i j : Fin (X * Y), j.val = i.val + 1 → P i ≠ q.τ ∧ P j = q.nx (P i)

/-- Two labellings never send a common non-terminal vertex the same way. -/
def LabDisj {X Y : ℕ} (q q' : QP X Y) : Prop :=
  ∀ v : ZMod X × ZMod Y, v ≠ q.τ → v ≠ q'.τ → q.lab v ≠ q'.lab v

namespace M4b

/-- Index of the coset of `v` modulo `⟨w⟩`, `w = (1,-1)`. -/
def cidx (X Y : ℕ) (v : ZMod X × ZMod Y) : ℕ := (v.1.val + v.2.val) % Nat.gcd X Y

/-- `r • w`, `w = (1,-1)`. -/
def wpt (X Y r : ℕ) : ZMod X × ZMod Y := ((r : ZMod X), -((r : ℕ) : ZMod Y))

theorem stp_true {X Y : ℕ} : (stp true : ZMod X × ZMod Y) = (0, 1) := rfl

theorem stp_false {X Y : ℕ} : (stp false : ZMod X × ZMod Y) = (1, 0) := rfl

theorem stp_inj {X Y : ℕ} (hX : 2 ≤ X) {a b : Bool}
    (h : (stp a : ZMod X × ZMod Y) = stp b) : a = b := by
  have : Fact (1 < X) := ⟨by omega⟩
  cases a <;> cases b
  · rfl
  · rw [stp_true, stp_false] at h
    exact absurd (congrArg Prod.fst h) one_ne_zero
  · rw [stp_true, stp_false] at h
    exact absurd (congrArg Prod.fst h) zero_ne_one
  · rfl

/-- The coset index as an element of `ZMod g`. -/
def phi (X Y : ℕ) (v : ZMod X × ZMod Y) : ZMod (Nat.gcd X Y) :=
  ZMod.castHom (Nat.gcd_dvd_left X Y) (ZMod (Nat.gcd X Y)) v.1 +
    ZMod.castHom (Nat.gcd_dvd_right X Y) (ZMod (Nat.gcd X Y)) v.2

theorem phi_add (X Y : ℕ) (u v : ZMod X × ZMod Y) : phi X Y (u + v) = phi X Y u + phi X Y v := by
  simp only [phi, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem phi_stp (X Y : ℕ) (β : Bool) : phi X Y (stp β) = 1 := by
  cases β
  · rw [stp_false]; simp only [phi, map_one, map_zero, add_zero]
  · rw [stp_true]; simp only [phi, map_one, map_zero, zero_add]

theorem wpt_add (X Y r s : ℕ) : wpt X Y (r + s) = wpt X Y r + wpt X Y s := by
  unfold wpt
  rw [Prod.mk_add_mk, Nat.cast_add, Nat.cast_add, neg_add]

theorem wpt_lcm (X Y : ℕ) : wpt X Y (Nat.lcm X Y) = 0 := by
  simp only [wpt]
  rw [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_lcm_left X Y),
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_lcm_right X Y), neg_zero]
  rfl

theorem wpt_inj {X Y r s : ℕ} (_hX : 0 < X) (_hY : 0 < Y) (hr : r < Nat.lcm X Y)
    (hs : s < Nat.lcm X Y) (h : wpt X Y r = wpt X Y s) : r = s := by
  simp only [wpt, Prod.mk.injEq, neg_inj] at h
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff'] at h
  have k1 : Nat.lcm X Y ∣ r - s := Nat.lcm_dvd
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.1))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.2))
  have k2 : Nat.lcm X Y ∣ s - r := Nat.lcm_dvd
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.1.symm))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.2.symm))
  have e1 := Nat.eq_zero_of_dvd_of_lt k1 (by omega)
  have e2 := Nat.eq_zero_of_dvd_of_lt k2 (by omega)
  omega

theorem phi_wpt (X Y r : ℕ) : phi X Y (wpt X Y r) = 0 := by
  simp only [phi, wpt, map_neg, map_natCast, add_neg_cancel]

theorem cidx_eq {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (v : ZMod X × ZMod Y) :
    cidx X Y v = (phi X Y v).val := by
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  unfold cidx phi
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val, ← Nat.cast_add,
    ZMod.val_natCast]

theorem cidx_lt {X Y : ℕ} (hX : 0 < X) (_hY : 0 < Y) (v : ZMod X × ZMod Y) :
    cidx X Y v < Nat.gcd X Y :=
  Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ hX)

theorem cidx_stp {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (v : ZMod X × ZMod Y) (β : Bool) :
    cidx X Y (v + stp β) = (cidx X Y v + 1) % Nat.gcd X Y := by
  have : NeZero (Nat.gcd X Y) := ⟨(Nat.gcd_pos_of_pos_left _ hX).ne'⟩
  rw [cidx_eq hX hY, cidx_eq hX hY, phi_add, phi_stp, ZMod.val_add, ZMod.val_one_eq_one_mod,
    Nat.add_mod_mod]

theorem same_coset {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (u v : ZMod X × ZMod Y) :
    cidx X Y u = cidx X Y v ↔ ∃ r : ℕ, r < Nat.lcm X Y ∧ v = u + wpt X Y r := by
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  have : NeZero (Nat.gcd X Y) := ⟨(Nat.gcd_pos_of_pos_left _ hX).ne'⟩
  constructor
  · intro h
    rw [cidx_eq hX hY, cidx_eq hX hY] at h
    have hp : phi X Y u = phi X Y v := ZMod.val_injective _ h
    have cv1 : (((v.1 - u.1).val : ℕ) : ZMod (Nat.gcd X Y)) =
        ZMod.castHom (Nat.gcd_dvd_left X Y) (ZMod (Nat.gcd X Y)) (v.1 - u.1) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have cv2 : (((u.2 - v.2).val : ℕ) : ZMod (Nat.gcd X Y)) =
        ZMod.castHom (Nat.gcd_dvd_right X Y) (ZMod (Nat.gcd X Y)) (u.2 - v.2) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hpq : (((v.1 - u.1).val : ℕ) : ZMod (Nat.gcd X Y)) = (((u.2 - v.2).val : ℕ) : ZMod (Nat.gcd X Y)) := by
      rw [cv1, cv2, map_sub, map_sub]
      unfold phi at hp
      linear_combination (-1 : ZMod (Nat.gcd X Y)) * hp
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 hpq
    refine ⟨(Nat.chineseRemainder' hm).1, Nat.chineseRemainder'_lt_lcm hm (by omega) (by omega), ?_⟩
    have e1 : (((Nat.chineseRemainder' hm).1 : ℕ) : ZMod X) = v.1 - u.1 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.chineseRemainder' hm).2.1, ZMod.natCast_zmod_val]
    have e2 : (((Nat.chineseRemainder' hm).1 : ℕ) : ZMod Y) = u.2 - v.2 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.chineseRemainder' hm).2.2, ZMod.natCast_zmod_val]
    unfold wpt
    rw [e1, e2]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · rintro ⟨r, -, rfl⟩
    rw [cidx_eq hX hY, cidx_eq hX hY, phi_add, phi_wpt, add_zero]

theorem cidx_add_wpt {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (x : ZMod X × ZMod Y) (r : ℕ) :
    cidx X Y (x + wpt X Y r) = cidx X Y x := by
  rw [cidx_eq hX hY, cidx_eq hX hY, phi_add, phi_wpt, add_zero]

theorem wpt_zero (X Y : ℕ) : wpt X Y 0 = 0 := by
  unfold wpt
  rw [Nat.cast_zero, Nat.cast_zero, neg_zero]
  rfl

theorem tau_ne {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (τ : ZMod X × ZMod Y) {r : ℕ} (h1 : 1 ≤ r)
    (hr : r < Nat.lcm X Y) : τ + wpt X Y r ≠ τ := by
  intro h
  have h' : τ + wpt X Y r = τ + wpt X Y 0 := by rw [wpt_zero, add_zero]; exact h
  have := wpt_inj hX hY hr (Nat.lcm_pos hX hY) (add_left_cancel h')
  omega

theorem kappa_w {X Y κ : ℕ} (hκ : IsKappa X Y κ) :
    (((Nat.gcd X Y : ℕ) : ZMod X), (0 : ZMod Y)) = wpt X Y κ := by
  unfold wpt
  rw [hκ.1, hκ.2, neg_zero]

/-- L2.3 (Rankin): an `a`-traveller pushes `a` forward along `w`. -/
theorem propagate {X Y : ℕ} (q : QP X Y) (hq : q.Inj) (x : ZMod X × ZMod Y) (hx : x ≠ q.τ)
    (ha : q.lab x = false) (h1 : x + wpt X Y 1 ≠ q.τ) : q.lab (x + wpt X Y 1) = false := by
  by_contra hb
  have hb' : q.lab (x + wpt X Y 1) = true := by simpa using hb
  have e : q.nx (x + wpt X Y 1) = q.nx x := by
    show x + wpt X Y 1 + stp (q.lab (x + wpt X Y 1)) = x + stp (q.lab x)
    rw [hb', ha, stp_true, stp_false, add_assoc]
    congr 1
    simp only [wpt, Nat.cast_one, Prod.mk_add_mk, add_zero, neg_add_cancel]
  have := hq _ _ h1 hx e
  rw [this, ha] at hb'
  exact Bool.false_ne_true hb'

theorem prop_all {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj)
    (x : ZMod X × ZMod Y) (hx : cidx X Y x ≠ cidx X Y q.τ) (ha : q.lab x = false) :
    ∀ s : ℕ, q.lab (x + wpt X Y s) = false := by
  have ne : ∀ r : ℕ, x + wpt X Y r ≠ q.τ := by
    intro r h; apply hx; rw [← h, cidx_add_wpt hX hY]
  intro s
  induction s with
  | zero => rw [wpt_zero, add_zero]; exact ha
  | succ s ih =>
    rw [wpt_add, ← add_assoc]
    refine propagate q hq _ (ne s) ih ?_
    rw [add_assoc, ← wpt_add]; exact ne _

theorem prop_seg {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj) {r : ℕ} (h1 : 1 ≤ r)
    (ha : q.lab (q.τ + wpt X Y r) = false) :
    ∀ k : ℕ, r + k < Nat.lcm X Y → q.lab (q.τ + wpt X Y (r + k)) = false := by
  intro k
  induction k with
  | zero => intro _; simpa using ha
  | succ k ih =>
    intro hk
    have h := propagate q hq _ (tau_ne hX hY q.τ (by omega) (by omega)) (ih (by omega)) (by
      rw [add_assoc, ← wpt_add]; exact tau_ne hX hY q.τ (by omega) hk)
    have e : r + (k + 1) = r + k + 1 := by omega
    rw [e]
    rwa [add_assoc, ← wpt_add] at h

/-- Housman: non-terminal cosets travel uniformly. -/
theorem uniform {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj)
    (u v : ZMod X × ZMod Y) (hu : cidx X Y u ≠ cidx X Y q.τ) (huv : cidx X Y u = cidx X Y v) :
    q.lab u = q.lab v := by
  obtain ⟨r, hr, rfl⟩ := (same_coset hX hY u v).1 huv
  cases hu' : q.lab u
  · exact (prop_all hX hY q hq u hu hu' r).symm
  · by_contra hc
    have hv : q.lab (u + wpt X Y r) = false := by
      revert hc; cases q.lab (u + wpt X Y r) <;> simp
    have hv2 : cidx X Y (u + wpt X Y r) ≠ cidx X Y q.τ := by rw [cidx_add_wpt hX hY]; exact hu
    have := prop_all hX hY q hq _ hv2 hv (Nat.lcm X Y - r)
    rw [add_assoc, ← wpt_add, Nat.add_sub_of_le hr.le, wpt_lcm, add_zero, hu'] at this
    exact Bool.noConfusion this

/-- Housman: on the terminal coset the `b`-travellers are `τ + r • w`, `1 ≤ r ≤ d`. -/
theorem term_seg {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj) :
    ∃ d : ℕ, d < Nat.lcm X Y ∧ ∀ r : ℕ, 1 ≤ r → r < Nat.lcm X Y →
      (q.lab (q.τ + wpt X Y r) = true ↔ r ≤ d) := by
  have hL := Nat.lcm_pos hX hY
  refine ⟨Nat.findGreatest (fun r => 1 ≤ r ∧ q.lab (q.τ + wpt X Y r) = true) (Nat.lcm X Y - 1),
    lt_of_le_of_lt (Nat.findGreatest_le _) (by omega), ?_⟩
  intro r h1 hr
  constructor
  · intro h
    exact Nat.le_findGreatest (by omega) ⟨h1, h⟩
  · intro hrd
    by_contra hc
    have hf : q.lab (q.τ + wpt X Y r) = false := by
      revert hc; cases q.lab (q.τ + wpt X Y r) <;> simp
    set d := Nat.findGreatest (fun r => 1 ≤ r ∧ q.lab (q.τ + wpt X Y r) = true)
      (Nat.lcm X Y - 1) with hd
    have hdL : d ≤ Nat.lcm X Y - 1 := Nat.findGreatest_le _
    have hP := Nat.findGreatest_of_ne_zero hd.symm (by omega)
    have := prop_seg hX hY q hq h1 hf (d - r) (by omega)
    rw [Nat.add_sub_of_le hrd] at this
    rw [this] at hP
    exact Bool.false_ne_true hP.2

/-- Number of non-terminal cosets travelling by `b` (coset `j` is represented by `(j, 0)`). -/
def tB {X Y : ℕ} (q : QP X Y) : ℕ :=
  ((Finset.range (Nat.gcd X Y)).filter
    (fun j => j ≠ cidx X Y q.τ ∧ q.lab (((j : ℕ) : ZMod X), (0 : ZMod Y)) = true)).card

theorem cidx_j {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) {j : ℕ} (hj : j < Nat.gcd X Y) :
    cidx X Y (((j : ℕ) : ZMod X), (0 : ZMod Y)) = j := by
  have : NeZero Y := ⟨by omega⟩
  have : NeZero X := ⟨by omega⟩
  unfold cidx
  simp only [ZMod.val_natCast, ZMod.val_zero, add_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left X Y), Nat.mod_eq_of_lt hj]

theorem coset_eq {X Y : ℕ} [NeZero X] [NeZero Y] (b : ZMod X × ZMod Y) :
    Finset.univ.filter (fun v => cidx X Y v = cidx X Y b) =
      (Finset.range (Nat.lcm X Y)).image (fun r => b + wpt X Y r) := by
  have hX : 0 < X := Nat.pos_of_ne_zero (NeZero.ne X)
  have hY : 0 < Y := Nat.pos_of_ne_zero (NeZero.ne Y)
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  rw [eq_comm, same_coset hX hY]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩

theorem coset_card {X Y : ℕ} [NeZero X] [NeZero Y] (b : ZMod X × ZMod Y) :
    (Finset.univ.filter (fun v => cidx X Y v = cidx X Y b)).card = Nat.lcm X Y := by
  have hX : 0 < X := Nat.pos_of_ne_zero (NeZero.ne X)
  have hY : 0 < Y := Nat.pos_of_ne_zero (NeZero.ne Y)
  rw [coset_eq, Finset.card_image_of_injOn, Finset.card_range]
  intro r hr s hs h
  have h' : b + wpt X Y r = b + wpt X Y s := h
  simp only [Finset.coe_range, Set.mem_Iio] at hr hs
  exact wpt_inj hX hY hr hs (add_left_cancel h')

/-- `δ_b = tB * L + d` with the `d` of `term_seg`. -/
theorem count {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj) (d : ℕ)
    (hd : d < Nat.lcm X Y) (hseg : ∀ r : ℕ, 1 ≤ r → r < Nat.lcm X Y →
      (q.lab (q.τ + wpt X Y r) = true ↔ r ≤ d)) :
    q.nB = tB q * Nat.lcm X Y + d := by
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  have hcg : cidx X Y q.τ < Nat.gcd X Y := cidx_lt hX hY _
  unfold QP.nB
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := cidx X Y) (t := Finset.range (Nat.gcd X Y))
    (fun x _ => Finset.mem_range.2 (cidx_lt hX hY x))]
  have hfib : ∀ j ∈ Finset.range (Nat.gcd X Y),
      ((Finset.univ.filter (fun v => v ≠ q.τ ∧ q.lab v = true)).filter
        (fun v => cidx X Y v = j)).card =
        (if j ≠ cidx X Y q.τ ∧ q.lab (((j : ℕ) : ZMod X), (0 : ZMod Y)) = true then
          Nat.lcm X Y else 0) + (if j = cidx X Y q.τ then d else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjc : j = cidx X Y q.τ
    · rw [if_neg (fun h => h.1 hjc), if_pos hjc, zero_add]
      have hset : ((Finset.univ.filter (fun v => v ≠ q.τ ∧ q.lab v = true)).filter
          (fun v => cidx X Y v = j)) = (Finset.Icc 1 d).image (fun r => q.τ + wpt X Y r) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hv, hl⟩, hcv⟩
          obtain ⟨r, hr, rfl⟩ := (same_coset hX hY q.τ v).1 (by rw [hcv, hjc])
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with h0 | h0
            · rw [h0, wpt_zero, add_zero] at hv
              exact absurd rfl hv
            · exact h0
          exact ⟨r, ⟨hr1, (hseg r hr1 hr).1 hl⟩, rfl⟩
        · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨tau_ne hX hY _ h1 (by omega), (hseg r h1 (by omega)).2 h2⟩,
            by rw [cidx_add_wpt hX hY, hjc]⟩
      rw [hset, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
      intro r hr s hs h
      have h' : q.τ + wpt X Y r = q.τ + wpt X Y s := h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hr hs
      exact wpt_inj hX hY (by omega) (by omega) (add_left_cancel h')
    · rw [if_neg hjc, add_zero]
      have hj0 : cidx X Y (((j : ℕ) : ZMod X), (0 : ZMod Y)) = j := cidx_j hX hY hj
      by_cases hl : q.lab (((j : ℕ) : ZMod X), (0 : ZMod Y)) = true
      · rw [if_pos ⟨hjc, hl⟩]
        have hcc := coset_card (((j : ℕ) : ZMod X), (0 : ZMod Y))
        rw [hj0] at hcc
        rw [← hcc]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hv
          refine ⟨⟨fun h => hjc (by rw [← hv, h]), ?_⟩, hv⟩
          exact (uniform hX hY q hq _ v (by rw [hj0]; exact hjc) (by rw [hj0, hv])).symm.trans hl
      · rw [if_neg (fun h => hl h.2), Finset.card_eq_zero, Finset.filter_filter]
        apply Finset.filter_false_of_mem
        rintro v - ⟨⟨_, hl'⟩, hv⟩
        exact hl ((uniform hX hY q hq _ v (by rw [hj0]; exact hjc) (by rw [hj0, hv])).trans hl')
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hcg), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

theorem mod_cases {a g : ℕ} (h : a < 2 * g) : (a < g ∧ a % g = a) ∨ (g ≤ a ∧ a % g = a - g) := by
  by_cases h1 : a < g
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem modv {a b g : ℕ} (h : a = b ∨ a = b + g) (hb : b < g) : a % g = b := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hb
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem stp_eq {X Y : ℕ} (β : Bool) :
    (stp β : ZMod X × ZMod Y) =
      ((1 : ZMod X), (0 : ZMod Y)) - wpt X Y (if β = true then 1 else 0) := by
  cases β
  · rw [stp_false, if_neg (by simp), wpt_zero, sub_zero]
  · rw [stp_true, if_pos rfl]
    simp only [wpt, Nat.cast_one, Prod.mk_sub_mk, sub_self, sub_neg_eq_add, zero_add]

theorem nx_def {X Y : ℕ} (q : QP X Y) (v : ZMod X × ZMod Y) : q.nx v = v + stp (q.lab v) := rfl

theorem pos_formula {X Y : ℕ} (q : QP X Y) (x0 : ZMod X × ZMod Y) (j : ℕ) :
    q.nx^[j] x0 = x0 + (((j : ℕ) : ZMod X), (0 : ZMod Y)) -
      wpt X Y (∑ i ∈ Finset.range j, if q.lab (q.nx^[i] x0) = true then 1 else 0) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, Finset.range_zero, Finset.sum_empty,
      wpt_zero, sub_zero, Prod.mk_zero_zero, add_zero]
  | succ j ih =>
    have h1 : q.nx^[j + 1] x0 = q.nx^[j] x0 + stp (q.lab (q.nx^[j] x0)) :=
      Function.iterate_succ_apply' q.nx j x0
    have hj1 : ((((j + 1 : ℕ) : ZMod X)), (0 : ZMod Y)) =
        (((j : ℕ) : ZMod X), (0 : ZMod Y)) + (1, 0) := by
      rw [Prod.mk_add_mk, Nat.cast_succ, add_zero]
    rw [h1, Finset.sum_range_succ, wpt_add, stp_eq, hj1, ih]
    abel

/-- `r ↦ r • w` as a homomorphism on `ZMod L`. -/
def psi (X Y : ℕ) : ZMod (Nat.lcm X Y) →+ ZMod X × ZMod Y :=
  AddMonoidHom.prod (ZMod.castHom (Nat.dvd_lcm_left X Y) (ZMod X)).toAddMonoidHom
    (-(ZMod.castHom (Nat.dvd_lcm_right X Y) (ZMod Y)).toAddMonoidHom)

theorem psi_natCast (X Y n : ℕ) : psi X Y (n : ZMod (Nat.lcm X Y)) = wpt X Y n := by
  simp [psi, wpt]

theorem psi_val {X Y : ℕ} [NeZero (Nat.lcm X Y)] (x : ZMod (Nat.lcm X Y)) :
    wpt X Y x.val = psi X Y x := by
  rw [← psi_natCast, ZMod.natCast_zmod_val]

/-- Lemma 4.2, first return: `g` steps from `τ + r • w` (`r ≠ 0`) land on `τ + π(r) • w`,
and the intermediate vertices are off the terminal coset. -/
theorem first_return {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (κ : ℕ) (hκ : IsKappa X Y κ)
    (q : QP X Y) (hq : q.Inj) (t d : ℕ) (hd : d < Nat.lcm X Y)
    (hn : q.nB = t * Nat.lcm X Y + d) (r : ℕ) (hr1 : 1 ≤ r) (hr : r < Nat.lcm X Y) :
    q.nx^[Nat.gcd X Y] (q.τ + wpt X Y r) =
      q.τ + wpt X Y (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d
        (r : ZMod (Nat.lcm X Y))).val ∧
    ∀ j : ℕ, 1 ≤ j → j < Nat.gcd X Y →
      cidx X Y (q.nx^[j] (q.τ + wpt X Y r)) ≠ cidx X Y q.τ := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos hX0 hY0
  have : NeZero (Nat.lcm X Y) := ⟨by omega⟩
  have hg : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX0
  obtain ⟨d0, hd0, hseg⟩ := term_seg hX0 hY0 q hq
  have hc := count hX0 hY0 q hq d0 hd0 hseg
  rw [hn] at hc
  have e1 : (tB q * Nat.lcm X Y + d0) / Nat.lcm X Y = tB q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hd0, zero_add]
  have e2 : (t * Nat.lcm X Y + d) / Nat.lcm X Y = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hd, zero_add]
  have htB : tB q = t := by rw [← e1, ← e2, hc]
  have hdd : d0 = d := by rw [htB] at hc; omega
  subst hdd
  have hcg : cidx X Y q.τ < Nat.gcd X Y := cidx_lt hX0 hY0 _
  have hne : ∀ j, 1 ≤ j → j < Nat.gcd X Y →
      (cidx X Y q.τ + j) % Nat.gcd X Y ≠ cidx X Y q.τ := by
    intro j h1 h2
    rcases mod_cases (show cidx X Y q.τ + j < 2 * Nat.gcd X Y by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h4] <;> omega
  have hiter : ∀ j, cidx X Y (q.nx^[j] (q.τ + wpt X Y r)) = (cidx X Y q.τ + j) % Nat.gcd X Y := by
    intro j
    induction j with
    | zero => rw [Function.iterate_zero_apply, cidx_add_wpt hX0 hY0, add_zero, Nat.mod_eq_of_lt hcg]
    | succ j ih =>
      rw [Function.iterate_succ_apply', nx_def, cidx_stp hX0 hY0, ih, Nat.mod_add_mod, add_assoc]
  have hlab : ∀ i, 1 ≤ i → i < Nat.gcd X Y → q.lab (q.nx^[i] (q.τ + wpt X Y r)) =
      q.lab ((((cidx X Y q.τ + i) % Nat.gcd X Y : ℕ) : ZMod X), (0 : ZMod Y)) := by
    intro i h1 h2
    have hm : (cidx X Y q.τ + i) % Nat.gcd X Y < Nat.gcd X Y := Nat.mod_lt _ hg
    exact (uniform hX0 hY0 q hq _ _ (by rw [cidx_j hX0 hY0 hm]; exact hne i h1 h2)
      (by rw [cidx_j hX0 hY0 hm, hiter])).symm
  obtain ⟨n, hn1⟩ : ∃ n, Nat.gcd X Y = n + 1 := ⟨Nat.gcd X Y - 1, by omega⟩
  have hneN : ∀ j, 1 ≤ j → j < n + 1 → (cidx X Y q.τ + j) % (n + 1) ≠ cidx X Y q.τ := by
    rw [← hn1]; exact hne
  have hcN : cidx X Y q.τ < n + 1 := by rw [← hn1]; exact hcg
  have ar1 : ∀ i, i < n →
      ((cidx X Y q.τ + (i + 1)) % (n + 1) + (n + 1) - cidx X Y q.τ - 1) % (n + 1) = i := by
    intro i hi
    rcases mod_cases (show cidx X Y q.τ + (i + 1) < 2 * (n + 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h2] <;> exact modv (by omega) (by omega)
  have ar2 : ∀ j, j < n + 1 → j ≠ cidx X Y q.τ →
      (cidx X Y q.τ + ((j + (n + 1) - cidx X Y q.τ - 1) % (n + 1) + 1)) % (n + 1) = j := by
    intro j hj hjc
    rcases mod_cases (show j + (n + 1) - cidx X Y q.τ - 1 < 2 * (n + 1) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> exact modv (by omega) (by omega)
  have lt2 : ∀ j, j < n + 1 → j ≠ cidx X Y q.τ → (j + (n + 1) - cidx X Y q.τ - 1) % (n + 1) < n := by
    intro j hj hjc
    rcases mod_cases (show j + (n + 1) - cidx X Y q.τ - 1 < 2 * (n + 1) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega
  have hcard : ((Finset.range n).filter (fun i => q.lab ((((cidx X Y q.τ + (i + 1)) % (n + 1) : ℕ) :
      ZMod X), (0 : ZMod Y)) = true)).card = tB q := by
    unfold tB
    rw [hn1]
    apply Finset.card_nbij' (fun i => (cidx X Y q.τ + (i + 1)) % (n + 1))
      (fun j => (j + (n + 1) - cidx X Y q.τ - 1) % (n + 1))
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨Nat.mod_lt _ (by omega), hneN (i + 1) (by omega) (by omega), hi.2⟩
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨lt2 j hj.1 hj.2.1, ?_⟩
      rw [ar2 j hj.1 hj.2.1]
      exact hj.2.2
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ar1 i hi.1
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact ar2 j hj.1 hj.2.1
  have hsum : (∑ i ∈ Finset.range (Nat.gcd X Y),
      if q.lab (q.nx^[i] (q.τ + wpt X Y r)) = true then 1 else 0) = t + if r ≤ d0 then 1 else 0 := by
    have h2 : ∀ i ∈ Finset.range n,
        (if q.lab (q.nx^[i + 1] (q.τ + wpt X Y r)) = true then (1 : ℕ) else 0) =
          (if q.lab ((((cidx X Y q.τ + (i + 1)) % (n + 1) : ℕ) : ZMod X), (0 : ZMod Y)) = true
            then 1 else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hlab (i + 1) (by omega) (by omega), hn1]
    rw [hn1, Finset.sum_range_succ', Function.iterate_zero_apply, Finset.sum_congr rfl h2,
      ← Finset.card_filter, hcard, htB]
    have hl0 : q.lab (q.τ + wpt X Y r) = true ↔ r ≤ d0 := hseg r hr1 hr
    simp only [hl0]
  refine ⟨?_, fun j h1 h2 => by rw [hiter]; exact hne j h1 h2⟩
  have hr0 : ((r : ℕ) : ZMod (Nat.lcm X Y)) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.eq_zero_of_dvd_of_lt h hr
    omega
  have hrv : ((r : ℕ) : ZMod (Nat.lcm X Y)).val = r := ZMod.val_cast_of_lt hr
  rw [pos_formula, hsum, kappa_w hκ, psi_val]
  unfold pi1
  rw [if_neg hr0, hrv]
  by_cases hrd : r ≤ d0
  · rw [if_pos hrd, if_pos hrd]
    simp only [← psi_natCast, Nat.cast_add, Nat.cast_one, map_add, map_sub]
    abel
  · rw [if_neg hrd, if_neg hrd]
    simp only [← psi_natCast, map_add, map_sub, add_zero]
    abel

theorem cidx_iter {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (j : ℕ) (v : ZMod X × ZMod Y) :
    cidx X Y (q.nx^[j] v) = (cidx X Y v + j) % Nat.gcd X Y := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt (cidx_lt hX hY v)]
  | succ j ih =>
    rw [Function.iterate_succ_apply', nx_def, cidx_stp hX hY, ih, Nat.mod_add_mod, add_assoc]

/-- One cycle of `π` forces every vertex to reach `τ`. -/
theorem reach_tau {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (κ : ℕ) (hκ : IsKappa X Y κ)
    (q : QP X Y) (hq : q.Inj) (t d : ℕ) (hd : d < Nat.lcm X Y)
    (hn : q.nB = t * Nat.lcm X Y + d)
    (h1 : OneCycle (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d)) :
    ∀ v : ZMod X × ZMod Y, ∃ k : ℕ, q.nx^[k] v = q.τ := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos hX0 hY0
  have : NeZero (Nat.lcm X Y) := ⟨by omega⟩
  have term : ∀ k r, r < Nat.lcm X Y →
      (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d)^[k]
        (r : ZMod (Nat.lcm X Y)) = 0 → ∃ m, q.nx^[m] (q.τ + wpt X Y r) = q.τ := by
    intro k
    induction k with
    | zero =>
      intro r hr h
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply, ZMod.natCast_eq_zero_iff] at h
      rw [Nat.eq_zero_of_dvd_of_lt h hr, wpt_zero, add_zero, Function.iterate_zero_apply]
    | succ k ih =>
      intro r hr h
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact ⟨0, by rw [h0, wpt_zero, add_zero, Function.iterate_zero_apply]⟩
      · obtain ⟨hf, -⟩ := first_return hX hY κ hκ q hq t d hd hn r h0 hr
        rw [Function.iterate_succ_apply] at h
        obtain ⟨m, hm⟩ := ih _ (ZMod.val_lt _) (by rw [ZMod.natCast_zmod_val]; exact h)
        exact ⟨m + Nat.gcd X Y, by rw [Function.iterate_add_apply, hf, hm]⟩
  intro v
  have hj := cidx_iter hX0 hY0 q (cidx X Y q.τ + Nat.gcd X Y - cidx X Y v) v
  have hv := cidx_lt hX0 hY0 v
  have e : cidx X Y v + (cidx X Y q.τ + Nat.gcd X Y - cidx X Y v) =
      cidx X Y q.τ + Nat.gcd X Y := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (cidx_lt hX0 hY0 _)] at hj
  obtain ⟨r, hr, hrv⟩ := (same_coset hX0 hY0 q.τ _).1 hj.symm
  obtain ⟨k, hk⟩ := h1 (r : ZMod (Nat.lcm X Y))
  obtain ⟨m, hm⟩ := term k r hr hk
  exact ⟨m + (cidx X Y q.τ + Nat.gcd X Y - cidx X Y v), by rw [Function.iterate_add_apply, hrv, hm]⟩

/-- No cycles: the distance to `τ` numbers the vertices. -/
theorem follows_of_reach {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj)
    (hr : ∀ v : ZMod X × ZMod Y, ∃ k : ℕ, q.nx^[k] v = q.τ) :
    ∃ P : Fin (X * Y) ≃ ZMod X × ZMod Y, Follows q P := by
  classical
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  obtain ⟨dist, hd_spec, hd_min⟩ : ∃ dist : ZMod X × ZMod Y → ℕ,
      (∀ v, q.nx^[dist v] v = q.τ) ∧ (∀ v k, q.nx^[k] v = q.τ → dist v ≤ k) :=
    ⟨fun v => Nat.find (hr v), fun v => Nat.find_spec (hr v), fun v _ h => Nat.find_min' (hr v) h⟩
  have hd0 : ∀ v, dist v = 0 ↔ v = q.τ := by
    intro v
    constructor
    · intro h
      have := hd_spec v
      rw [h] at this
      exact this
    · intro h
      have := hd_min v 0 (by rw [Function.iterate_zero_apply]; exact h)
      omega
  have hd_step : ∀ v, v ≠ q.τ → dist v = dist (q.nx v) + 1 := by
    intro v hv
    have h1 : dist v ≠ 0 := fun h => hv ((hd0 v).1 h)
    obtain ⟨k, hk⟩ : ∃ k, dist v = k + 1 := ⟨dist v - 1, by omega⟩
    have a1 : dist (q.nx v) ≤ k := hd_min _ k (by
      have := hd_spec v
      rw [hk, Function.iterate_succ_apply] at this
      exact this)
    have a2 : dist v ≤ dist (q.nx v) + 1 := hd_min _ _ (by
      rw [Function.iterate_succ_apply]; exact hd_spec _)
    omega
  have hd_inj : ∀ n u v, dist u = n → dist v = n → u = v := by
    intro n
    induction n with
    | zero => intro u v hu hv; rw [(hd0 u).1 hu, (hd0 v).1 hv]
    | succ n ih =>
      intro u v hu hv
      have nu : u ≠ q.τ := fun h => by have := (hd0 u).2 h; omega
      have nv : v ≠ q.τ := fun h => by have := (hd0 v).2 h; omega
      have e1 := hd_step u nu
      have e2 := hd_step v nv
      exact hq u v nu nv (ih _ _ (by omega) (by omega))
  have hd_iter : ∀ v i, i ≤ dist v → dist (q.nx^[i] v) = dist v - i := by
    intro v i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hne : q.nx^[i] v ≠ q.τ := fun h => by have := (hd0 _).2 h; omega
      have h2 := hd_step _ hne
      rw [Function.iterate_succ_apply']
      omega
  have hcard : Fintype.card (ZMod X × ZMod Y) = X * Y := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hd_lt : ∀ v, dist v < X * Y := by
    intro v
    have hinj : Set.InjOn (fun i => q.nx^[i] v) (Finset.range (dist v + 1) : Set ℕ) := by
      intro i hi j hj h
      have h' : q.nx^[i] v = q.nx^[j] v := h
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have a := hd_iter v i (by omega)
      have b := hd_iter v j (by omega)
      rw [h'] at a
      omega
    have := Finset.card_le_univ ((Finset.range (dist v + 1)).image (fun i => q.nx^[i] v))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at this
    omega
  let e : ZMod X × ZMod Y → Fin (X * Y) := fun v => ⟨dist v, hd_lt v⟩
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [hcard, Fintype.card_fin]⟩
    intro u v h
    have h' : dist u = dist v := congrArg Fin.val h
    exact hd_inj _ u v rfl h'.symm
  obtain ⟨P, hP⟩ : ∃ P : Fin (X * Y) ≃ ZMod X × ZMod Y,
      ∀ i : Fin (X * Y), dist (P i) = X * Y - (i.val + 1) := by
    refine ⟨Fin.revPerm.trans (Equiv.ofBijective e he).symm, fun i => ?_⟩
    have h1 : (Equiv.ofBijective e he) ((Fin.revPerm.trans (Equiv.ofBijective e he).symm) i) =
        Fin.rev i := by
      rw [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply]
    have h2 : dist ((Fin.revPerm.trans (Equiv.ofBijective e he).symm) i) = (Fin.rev i).val :=
      congrArg Fin.val h1
    rw [h2, Fin.val_rev]
  refine ⟨P, ?_⟩
  intro i j hij
  have a := hP i
  have b := hP j
  have hj := j.isLt
  have hne : P i ≠ q.τ := fun h => by have := (hd0 _).2 h; omega
  refine ⟨hne, ?_⟩
  have c := hd_step _ hne
  exact hd_inj _ _ _ rfl (by omega)

open Classical in
/-- `H_t(d)` (DMM Notation Htd), with `τ = (-1, 0)` on coset `g - 1`. -/
noncomputable def Hq (X Y t d : ℕ) : QP X Y where
  τ := ((-1 : ZMod X), (0 : ZMod Y))
  lab v := decide (cidx X Y v < t) ||
    decide (∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ v = ((-1 : ZMod X), (0 : ZMod Y)) + wpt X Y r)

theorem Hq_tau (X Y t d : ℕ) : (Hq X Y t d).τ = ((-1 : ZMod X), (0 : ZMod Y)) := rfl

theorem Hq_lab {X Y t d : ℕ} (v : ZMod X × ZMod Y) : (Hq X Y t d).lab v = true ↔
    (cidx X Y v < t ∨ ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ v = ((-1 : ZMod X), (0 : ZMod Y)) + wpt X Y r) := by
  simp only [Hq, Bool.or_eq_true, decide_eq_true_eq]

theorem cidx_m1 {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    cidx X Y ((-1 : ZMod X), (0 : ZMod Y)) = Nat.gcd X Y - 1 := by
  have h1 := cidx_stp hX hY ((-1 : ZMod X), (0 : ZMod Y)) false
  rw [stp_false, Prod.mk_add_mk, neg_add_cancel, add_zero] at h1
  have h0 : cidx X Y ((0 : ZMod X), (0 : ZMod Y)) = 0 := by
    simp [cidx]
  rw [h0] at h1
  have hl := cidx_lt hX hY ((-1 : ZMod X), (0 : ZMod Y))
  rcases mod_cases (show cidx X Y ((-1 : ZMod X), (0 : ZMod Y)) + 1 < 2 * Nat.gcd X Y by omega) with
    ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] at h1 <;> omega

theorem Hq_inj {X Y t d : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (_ht : t < Nat.gcd X Y)
    (hd : d < Nat.lcm X Y) : (Hq X Y t d).Inj := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have key : ∀ a b : ZMod X × ZMod Y, a ≠ ((-1 : ZMod X), (0 : ZMod Y)) →
      b ≠ ((-1 : ZMod X), (0 : ZMod Y)) → (Hq X Y t d).lab a = false →
      (Hq X Y t d).lab b = true → a + stp false = b + stp true → False := by
    intro a b ha hb la lb hab
    have hba : b = a + wpt X Y 1 := by
      rw [stp_false, stp_true] at hab
      simp only [wpt, Nat.cast_one]
      have h2 : b = a + (1, 0) - (0, 1) := by rw [hab, add_sub_cancel_right]
      rw [h2, add_sub_assoc, Prod.mk_sub_mk, sub_zero, zero_sub]
    have hcb : cidx X Y b = cidx X Y a := by rw [hba, cidx_add_wpt hX0 hY0]
    rw [Hq_lab] at lb
    have la' : ¬ (cidx X Y a < t ∨
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ a = ((-1 : ZMod X), (0 : ZMod Y)) + wpt X Y r) := by
      rw [← Hq_lab, la]
      simp
    rcases lb with h | ⟨r, hr1, hrd, hr⟩
    · exact la' (Or.inl (by rw [← hcb]; exact h))
    · have hca : cidx X Y a = cidx X Y ((-1 : ZMod X), (0 : ZMod Y)) := by
        rw [← hcb, hr, cidx_add_wpt hX0 hY0]
      obtain ⟨r0, hr0, ha0⟩ := (same_coset hX0 hY0 _ a).1 hca.symm
      have hr01 : 1 ≤ r0 := by
        rcases Nat.eq_zero_or_pos r0 with h0 | h0
        · exfalso
          apply ha
          rw [ha0, h0, wpt_zero, add_zero]
        · exact h0
      have hb0 : b = ((-1 : ZMod X), (0 : ZMod Y)) + wpt X Y (r0 + 1) := by
        rw [hba, ha0, add_assoc, ← wpt_add]
      have hr0d : d < r0 := by
        by_contra hh
        exact la' (Or.inr ⟨r0, hr01, by omega, ha0⟩)
      rcases Nat.lt_or_ge (r0 + 1) (Nat.lcm X Y) with hlt | hge
      · have h3 : wpt X Y (r0 + 1) = wpt X Y r := by
          rw [hb0] at hr
          exact add_left_cancel hr
        have := wpt_inj hX0 hY0 hlt (by omega) h3
        omega
      · have e : r0 + 1 = Nat.lcm X Y := by omega
        rw [e, wpt_lcm, add_zero] at hb0
        exact hb hb0
  intro u v hu hv huv
  rw [Hq_tau] at hu hv
  rw [nx_def, nx_def] at huv
  cases hlu : (Hq X Y t d).lab u <;> cases hlv : (Hq X Y t d).lab v
  · rw [hlu, hlv] at huv
    exact add_right_cancel huv
  · rw [hlu, hlv] at huv
    exact (key u v hu hv hlu hlv huv).elim
  · rw [hlu, hlv] at huv
    exact (key v u hv hu hlv hlu huv.symm).elim
  · rw [hlu, hlv] at huv
    exact add_right_cancel huv

theorem Hq_nB {X Y t d : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (ht : t < Nat.gcd X Y)
    (hd : d < Nat.lcm X Y) : (Hq X Y t d).nB = t * Nat.lcm X Y + d := by
  have hX0 : 0 < X := by omega
  have hY0 : 0 < Y := by omega
  have hseg : ∀ r : ℕ, 1 ≤ r → r < Nat.lcm X Y →
      ((Hq X Y t d).lab ((Hq X Y t d).τ + wpt X Y r) = true ↔ r ≤ d) := by
    intro r h1 hr
    rw [Hq_tau, Hq_lab, cidx_add_wpt hX0 hY0, cidx_m1 hX0 hY0]
    constructor
    · rintro (h | ⟨r', h1', h2', h3'⟩)
      · omega
      · have := wpt_inj hX0 hY0 hr (by omega) (add_left_cancel h3')
        omega
    · intro h
      exact Or.inr ⟨r, h1, h, rfl⟩
  have htB : tB (Hq X Y t d) = t := by
    unfold tB
    rw [Hq_tau, cidx_m1 hX0 hY0]
    convert Finset.card_range t using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hjne, hl⟩
      rw [Hq_lab, cidx_j hX0 hY0 hj] at hl
      rcases hl with h | ⟨r, -, -, hr⟩
      · exact h
      · exfalso
        apply hjne
        have := congrArg (cidx X Y) hr
        rw [cidx_add_wpt hX0 hY0, cidx_m1 hX0 hY0, cidx_j hX0 hY0 hj] at this
        exact this
    · intro hj
      refine ⟨by omega, by omega, ?_⟩
      rw [Hq_lab, cidx_j hX0 hY0 (by omega)]
      exact Or.inl hj
  rw [count hX0 hY0 _ (Hq_inj hX hY ht hd) d hd hseg, htB]

end M4b

/-- anydelta (DMM Lemma anydelta). -/
theorem qp_exists {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (k : ℕ) (hk : k < X * Y) :
    ∃ q : QP X Y, q.Inj ∧ q.nB = k := by
  have hL : 0 < Nat.lcm X Y := Nat.lcm_pos (by omega) (by omega)
  have hN : Nat.gcd X Y * Nat.lcm X Y = X * Y := Nat.gcd_mul_lcm X Y
  have ht : k / Nat.lcm X Y < Nat.gcd X Y := by
    rw [Nat.div_lt_iff_lt_mul hL, hN]
    exact hk
  refine ⟨M4b.Hq X Y (k / Nat.lcm X Y) (k % Nat.lcm X Y),
    M4b.Hq_inj hX hY ht (Nat.mod_lt _ hL), ?_⟩
  rw [M4b.Hq_nB hX hY ht (Nat.mod_lt _ hL), Nat.div_add_mod']

/-- Lemma 4.2 (one-cycle direction) + samedelta: the criterion `thm44` uses twice. -/
theorem qp_ham {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (κ : ℕ) (hκ : IsKappa X Y κ)
    (q : QP X Y) (hq : q.Inj) (t d : ℕ) (hd : d < Nat.lcm X Y)
    (hn : q.nB = t * Nat.lcm X Y + d)
    (h1 : OneCycle (pi1 (Nat.lcm X Y) ((κ : ZMod (Nat.lcm X Y)) - (t : ZMod (Nat.lcm X Y))) d)) :
    ∃ P : Fin (X * Y) ≃ ZMod X × ZMod Y, Follows q P :=
  M4b.follows_of_reach (by omega) (by omega) q hq (M4b.reach_tau hX hY κ hκ q hq t d hd hn h1)

/-- The initial vertex `ι`: the only vertex without an in-arc. -/
theorem qp_iota {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (q : QP X Y) (hq : q.Inj) :
    ∃ ι : ZMod X × ZMod Y, (∀ v, v ≠ q.τ → q.nx v ≠ ι) ∧
      ∀ z, z ≠ ι → ∃ v, v ≠ q.τ ∧ q.nx v = z := by
  classical
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  set S := (Finset.univ.filter (fun v : ZMod X × ZMod Y => v ≠ q.τ)).image q.nx with hS
  have hcS : S.card = Fintype.card (ZMod X × ZMod Y) - 1 := by
    rw [hS, Finset.card_image_of_injOn]
    · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · intro u hu v hv h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact hq u v hu hv h
  have hpos : 0 < Fintype.card (ZMod X × ZMod Y) := Fintype.card_pos
  have hc : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcS]
    omega
  obtain ⟨ι, hι⟩ := Finset.card_eq_one.1 hc
  refine ⟨ι, ?_, ?_⟩
  · intro v hv he
    have h1 : ι ∈ Finset.univ \ S := by rw [hι]; exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff] at h1
    exact h1.2 (Finset.mem_image.2 ⟨v, by simp [hv], he⟩)
  · intro z hz
    have h1 : z ∈ S := by
      by_contra hn
      have h2 : z ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn⟩
      rw [hι, Finset.mem_singleton] at h2
      exact hz h2
    obtain ⟨v, hv, he⟩ := Finset.mem_image.1 h1
    exact ⟨v, (Finset.mem_filter.1 hv).2, he⟩

theorem ham_of_follows {X Y : ℕ} (q : QP X Y) (P : Fin (X * Y) ≃ ZMod X × ZMod Y)
    (hP : Follows q P) : IsHam2 P := by
  intro i j hij
  obtain ⟨_, h⟩ := hP i j hij
  unfold Arc2
  rw [h, QP.nx, add_sub_cancel_left]
  cases q.lab (P i)
  · left; rfl
  · right; rfl

theorem disj_of_follows {X Y : ℕ} (hX : 2 ≤ X) (q q' : QP X Y) (P Q : Fin (X * Y) ≃ ZMod X × ZMod Y)
    (hqq : LabDisj q q') (hP : Follows q P) (hQ : Follows q' Q) : DisjShift P Q 0 := by
  rintro i j i' j' hij hij' ⟨h1, h2⟩
  rw [add_zero] at h1 h2
  obtain ⟨n1, e1⟩ := hP i j hij
  obtain ⟨n2, e2⟩ := hQ i' j' hij'
  have hv : q.nx (P i) = q'.nx (P i) := by rw [← e1, h2, e2, h1]
  unfold QP.nx at hv
  have hl := M4b.stp_inj hX (add_left_cancel hv)
  exact hqq (P i) n1 (by rw [h1]; exact n2) hl
-- ==== M4b END ====

-- ==== M4a BEGIN ====
namespace M4a

/-- Number of points where `f` is `true`. -/
def cnt {V : Type*} [Fintype V] (f : V → Bool) : ℕ :=
  (Finset.univ.filter (fun v => f v = true)).card

theorem card_ne_add {V : Type*} [Fintype V] [DecidableEq V] (f : V → Bool) (c : V) :
    (Finset.univ.filter (fun v => v ≠ c ∧ f v = true)).card + (f c).toNat = cnt f := by
  unfold cnt
  cases h : f c
  · rw [Bool.toNat_false, Nat.add_zero]
    congr 1
    apply Finset.filter_congr
    intro v _
    constructor
    · exact fun hv => hv.2
    · intro hv
      refine ⟨?_, hv⟩
      rintro rfl
      rw [h] at hv
      simp at hv
  · have hm : c ∈ Finset.univ.filter (fun v => f v = true) := by simp [h]
    rw [← Finset.card_erase_add_one hm, Bool.toNat_true]
    congr 2
    ext v
    simp [Finset.mem_erase]

theorem cnt_modify {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Bool) (c : V)
    (a b : Bool) (hf : f c = a) (hg : g c = b) (h : ∀ v, v ≠ c → g v = f v) :
    cnt g + a.toNat = cnt f + b.toNat := by
  rw [← card_ne_add f c, ← card_ne_add g c, hf, hg]
  have e : Finset.univ.filter (fun v => v ≠ c ∧ g v = true) =
      Finset.univ.filter (fun v => v ≠ c ∧ f v = true) := by
    apply Finset.filter_congr
    intro v _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← h v h1]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h v h1]
      exact h2
  rw [e]
  omega

theorem cnt_not {V : Type*} [Fintype V] (f : V → Bool) :
    cnt (fun v => !f v) + cnt f = Fintype.card V := by
  unfold cnt
  rw [← Finset.card_univ, add_comm,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => f v = true)]
  congr 1
  congr 1
  apply Finset.filter_congr
  intro v _
  simp

theorem exists_true_of_pos {V : Type*} [Fintype V] (f : V → Bool) (h : 0 < cnt f) :
    ∃ u, f u = true := by
  unfold cnt at h
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

theorem exists_false_of_lt {V : Type*} [Fintype V] (f : V → Bool)
    (h : cnt f < Fintype.card V) : ∃ u, f u = false := by
  have e := cnt_not f
  obtain ⟨u, hu⟩ := exists_true_of_pos (fun v => !f v) (by omega)
  exact ⟨u, by simpa using hu⟩

theorem nB_add {X Y : ℕ} [NeZero X] [NeZero Y] (q : QP X Y) :
    q.nB + (q.lab q.τ).toNat = cnt q.lab := by
  rw [← card_ne_add q.lab q.τ]
  congr 1
  unfold QP.nB
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_V {X Y : ℕ} [NeZero X] [NeZero Y] : Fintype.card (ZMod X × ZMod Y) = X * Y := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

theorem bool3 {a b : Bool} (h : a ≠ b) (c : Bool) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Injectivity criterion: every `z ≠ ι0` is entered by some vertex travelling
against its new label, and the only two candidate in-arcs of `ι0` include `τ'`. -/
theorem inj_crit {X Y : ℕ} (q' : QP X Y) (ι0 : ZMod X × ZMod Y) (c : Bool)
    (hτ : q'.τ = ι0 - stp c) (h : ∀ z, z ≠ ι0 → ∃ w, w + stp (!q'.lab w) = z) :
    q'.Inj := by
  intro u v hu hv huv
  unfold QP.nx at huv
  by_contra hne
  have hl : q'.lab u ≠ q'.lab v := by
    intro hl'
    apply hne
    rw [hl'] at huv
    exact add_right_cancel huv
  by_cases hz : u + stp (q'.lab u) = ι0
  · rcases bool3 hl c with hc | hc
    · apply hu
      rw [hτ, ← hz, hc, add_sub_cancel_right]
    · apply hv
      rw [hτ, ← hz, huv, hc, add_sub_cancel_right]
  · obtain ⟨w, hw⟩ := h _ hz
    rcases bool3 hl (!q'.lab w) with hc | hc
    · have e : w = u := by
        rw [hc] at hw
        exact add_right_cancel hw
      rw [e] at hc
      cases hb : q'.lab u <;> simp [hb] at hc
    · have e : w = v := by
        rw [hc, huv] at hw
        exact add_right_cancel hw
      rw [e] at hc
      cases hb : q'.lab v <;> simp [hb] at hc

/-- Construction A: terminal `ι - stp β₁`, labels complemented, `τ` relabelled `β₂`. -/
def qA {X Y : ℕ} (q : QP X Y) (ι : ZMod X × ZMod Y) (β₁ β₂ : Bool) : QP X Y :=
  ⟨ι - stp β₁, fun v => if v = q.τ then β₂ else !q.lab v⟩

theorem consA {X Y : ℕ} [NeZero X] [NeZero Y] (q : QP X Y) (ι : ZMod X × ZMod Y)
    (hι1 : ∀ v, v ≠ q.τ → q.nx v ≠ ι) (hι2 : ∀ z, z ≠ ι → ∃ v, v ≠ q.τ ∧ q.nx v = z)
    (β₁ β₂ : Bool) (hne : q.τ + stp β₁ ≠ ι) :
    (qA q ι β₁ β₂).Inj ∧ (qA q ι β₁ β₂).nB + β₁.toNat + q.nB + 1 = X * Y + β₂.toNat ∧
      LabDisj q (qA q ι β₁ β₂) := by
  have hττ : ι - stp β₁ ≠ q.τ := by
    intro h
    apply hne
    rw [← h, sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · apply inj_crit _ ι β₁ rfl
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hι2 z hz
    refine ⟨y, ?_⟩
    show y + stp (!(if y = q.τ then β₂ else !q.lab y)) = z
    rw [if_neg hy, Bool.not_not]
    exact hyz
  · have e1 := nB_add q
    have e2 : (qA q ι β₁ β₂).nB +
        (if ι - stp β₁ = q.τ then β₂ else !q.lab (ι - stp β₁)).toNat
        = cnt (fun v => if v = q.τ then β₂ else !q.lab v) := nB_add (qA q ι β₁ β₂)
    rw [if_neg hττ] at e2
    have hF0 : q.lab (ι - stp β₁) ≠ β₁ := by
      intro h
      apply hι1 _ hττ
      show ι - stp β₁ + stp (q.lab (ι - stp β₁)) = ι
      rw [h, sub_add_cancel]
    have e3 : (!q.lab (ι - stp β₁)) = β₁ := by
      revert hF0
      cases q.lab (ι - stp β₁) <;> cases β₁ <;> simp
    rw [e3] at e2
    have e4 := cnt_modify (fun v => !q.lab v) (fun v => if v = q.τ then β₂ else !q.lab v) q.τ
      (!q.lab q.τ) β₂ rfl (if_pos rfl) (fun v hv => if_neg hv)
    have e5 := cnt_not q.lab
    have e6 : (q.lab q.τ).toNat + (!q.lab q.τ).toNat = 1 := by
      cases q.lab q.τ <;> rfl
    rw [card_V] at e5
    omega
  · intro v hv1 _
    show q.lab v ≠ (if v = q.τ then β₂ else !q.lab v)
    rw [if_neg hv1]
    cases q.lab v <;> simp

/-- `q` with `τ` relabelled `β₀`. -/
def labE {X Y : ℕ} (q : QP X Y) (β₀ : Bool) (v : ZMod X × ZMod Y) : Bool :=
  if v = q.τ then β₀ else q.lab v

/-- Construction B: complement of `labE q β₀`, terminal `u`. -/
def qB {X Y : ℕ} (q : QP X Y) (β₀ : Bool) (u : ZMod X × ZMod Y) : QP X Y :=
  ⟨u, fun v => !labE q β₀ v⟩

theorem labE_tau {X Y : ℕ} (q : QP X Y) (β₀ : Bool) : labE q β₀ q.τ = β₀ := by
  unfold labE
  exact if_pos rfl

theorem labE_ne {X Y : ℕ} (q : QP X Y) (β₀ : Bool) (v : ZMod X × ZMod Y) (hv : v ≠ q.τ) :
    labE q β₀ v = q.lab v := by
  unfold labE
  exact if_neg hv

theorem cnt_labE {X Y : ℕ} [NeZero X] [NeZero Y] (q : QP X Y) (β₀ : Bool) :
    cnt (labE q β₀) = q.nB + β₀.toNat := by
  have e1 := nB_add q
  have e2 := cnt_modify q.lab (labE q β₀) q.τ (q.lab q.τ) β₀ rfl (labE_tau q β₀)
    (fun v hv => labE_ne q β₀ v hv)
  omega

theorem consB {X Y : ℕ} [NeZero X] [NeZero Y] (q : QP X Y) (hq : q.Inj) (ι : ZMod X × ZMod Y)
    (hι1 : ∀ v, v ≠ q.τ → q.nx v ≠ ι) (β₀ : Bool) (hβ : q.τ + stp β₀ = ι)
    (u : ZMod X × ZMod Y) (hu : labE q β₀ u = !β₀) :
    (qB q β₀ u).Inj ∧ (qB q β₀ u).nB + β₀.toNat + q.nB + β₀.toNat = X * Y ∧
      LabDisj q (qB q β₀ u) := by
  have hinj : Function.Injective (fun v => v + stp (labE q β₀ v)) := by
    intro x y hxy
    simp only at hxy
    by_cases hx : x = q.τ <;> by_cases hy : y = q.τ
    · rw [hx, hy]
    · exfalso
      apply hι1 y hy
      show y + stp (q.lab y) = ι
      rw [← labE_ne q β₀ y hy, ← hxy, hx, labE_tau]
      exact hβ
    · exfalso
      apply hι1 x hx
      show x + stp (q.lab x) = ι
      rw [← labE_ne q β₀ x hx, hxy, hy, labE_tau]
      exact hβ
    · rw [labE_ne q β₀ x hx, labE_ne q β₀ y hy] at hxy
      exact hq x y hx hy hxy
  have hsurj := Finite.surjective_of_injective hinj
  refine ⟨?_, ?_, ?_⟩
  · apply inj_crit _ (u + stp false) false (by show u = u + stp false - stp false; simp)
    intro z _
    obtain ⟨w, hw⟩ := hsurj z
    refine ⟨w, ?_⟩
    show w + stp (!!labE q β₀ w) = z
    rw [Bool.not_not]
    exact hw
  · have e1 : (qB q β₀ u).nB + (!labE q β₀ u).toNat = cnt (fun v => !labE q β₀ v) :=
      nB_add (qB q β₀ u)
    rw [hu, Bool.not_not] at e1
    have e2 := cnt_not (labE q β₀)
    have e3 := cnt_labE q β₀
    rw [card_V] at e2
    omega
  · intro v hv1 _
    show q.lab v ≠ !labE q β₀ v
    rw [labE_ne q β₀ v hv1]
    cases q.lab v <;> simp

/-- DMM Lemma makedisjoint, as used: from a quasi-path with `δ_b = k`, a label-disjoint
quasi-path with `δ_b = k'`, whenever `N - 2 ≤ k + k' ≤ N`. -/
theorem makedisjoint {X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (q : QP X Y) (hq : q.Inj) (k' : ℕ)
    (hk' : k' < X * Y) (h1 : X * Y ≤ q.nB + k' + 2) (h2 : q.nB + k' ≤ X * Y) :
    ∃ q' : QP X Y, q'.Inj ∧ q'.nB = k' ∧ LabDisj q q' := by
  have : NeZero X := ⟨by omega⟩
  have : NeZero Y := ⟨by omega⟩
  have : Fact (1 < X) := ⟨by omega⟩
  obtain ⟨ι, hι1, hι2⟩ := qp_iota (by omega) (by omega) q hq
  have hab : (stp false : ZMod X × ZMod Y) ≠ stp true := by
    intro h
    have h1 : (stp false : ZMod X × ZMod Y).1 = (stp true : ZMod X × ZMod Y).1 := by rw [h]
    revert h1
    simp [stp]
  have hNV := card_V (X := X) (Y := Y)
  rcases (by omega : q.nB + k' = X * Y ∨ q.nB + k' + 1 = X * Y ∨ q.nB + k' + 2 = X * Y)
    with hj | hj | hj
  · by_cases ha : q.τ + stp false = ι
    · obtain ⟨u, hu⟩ := exists_true_of_pos (labE q false)
        (by rw [cnt_labE, Bool.toNat_false]; omega)
      obtain ⟨h1, h2, h3⟩ := consB q hq ι hι1 false ha u hu
      refine ⟨qB q false u, h1, ?_, h3⟩
      rw [Bool.toNat_false] at h2
      omega
    · obtain ⟨h1, h2, h3⟩ := consA q ι hι1 hι2 false true ha
      refine ⟨_, h1, ?_, h3⟩
      rw [Bool.toNat_false, Bool.toNat_true] at h2
      omega
  · by_cases ha : q.τ + stp false = ι
    · have hb : q.τ + stp true ≠ ι := by
        intro hb
        exact hab (add_left_cancel (ha.trans hb.symm))
      obtain ⟨h1, h2, h3⟩ := consA q ι hι1 hι2 true true hb
      refine ⟨_, h1, ?_, h3⟩
      rw [Bool.toNat_true] at h2
      omega
    · obtain ⟨h1, h2, h3⟩ := consA q ι hι1 hι2 false false ha
      refine ⟨_, h1, ?_, h3⟩
      rw [Bool.toNat_false] at h2
      omega
  · by_cases hb : q.τ + stp true = ι
    · obtain ⟨u, hu⟩ := exists_false_of_lt (labE q true)
        (by rw [cnt_labE, Bool.toNat_true, hNV]; omega)
      obtain ⟨h1, h2, h3⟩ := consB q hq ι hι1 true hb u hu
      refine ⟨qB q true u, h1, ?_, h3⟩
      rw [Bool.toNat_true] at h2
      omega
    · obtain ⟨h1, h2, h3⟩ := consA q ι hι1 hι2 true false hb
      refine ⟨_, h1, ?_, h3⟩
      rw [Bool.toNat_false, Bool.toNat_true] at h2
      omega

end M4a

/-- DMM Theorem 4.4: two arc-disjoint hamiltonian paths in `C_X □ C_Y`. -/
theorem thm44 (X Y : ℕ) (hX : 2 ≤ X) (hY : 2 ≤ Y) : Nonempty (ADPair X Y) := by
  obtain ⟨κ, hκ, t, t', d, d', ht, ht', hd, hd', hlo, hhi, c1, c2⟩ := core X Y hX hY
  have hN : Nat.gcd X Y * Nat.lcm X Y = X * Y := Nat.gcd_mul_lcm X Y
  have hk : t * Nat.lcm X Y + d < X * Y := by
    have h3 : (t + 1) * Nat.lcm X Y ≤ Nat.gcd X Y * Nat.lcm X Y := Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  have hk' : t' * Nat.lcm X Y + d' < X * Y := by
    have h3 : (t' + 1) * Nat.lcm X Y ≤ Nat.gcd X Y * Nat.lcm X Y := Nat.mul_le_mul_right _ ht'
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  obtain ⟨q, hq, hqn⟩ := qp_exists hX hY _ hk
  obtain ⟨q', hq', hqn', hdj⟩ := M4a.makedisjoint hX hY q hq _ hk' (by rw [hqn]; omega)
    (by rw [hqn]; omega)
  obtain ⟨P, hP⟩ := qp_ham hX hY κ hκ q hq t d hd hqn c1
  obtain ⟨Q, hQ⟩ := qp_ham hX hY κ hκ q' hq' t' d' hd' hqn' c2
  exact ⟨⟨P, Q, ham_of_follows q P hP, ham_of_follows q' Q hQ, disj_of_follows hX q q' P Q hdj hP hQ⟩⟩
-- ==== M4a END ====

-- ==== T BEGIN ====
/-- Park, Theorem threecycles: classical split on a hamiltonian cycle of `C_m □ C_n`. -/
theorem main_final : type_of% @OMA.S_arxiv_2203_11017.main := by
  apply main_of_good
  intro m n l hm hn hl
  by_cases hHC : ∃ H : Fin (m * n) ≃ ZMod m × ZMod n, IsHC2 H
  · obtain ⟨H, hH⟩ := hHC
    have hmn : 2 ≤ m * n := by nlinarith
    obtain ⟨A⟩ := thm44 (m * n) l hmn hl
    exact good_of_hc hm hn hl H hH A
  · have hpos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
    obtain ⟨A⟩ := thm44 m n hm hn
    have nc : ∀ P : Fin (m * n) ≃ ZMod m × ZMod n, IsHam2 P → NoClose hpos P := by
      intro P hP hc
      exact hHC ⟨P, hP, hpos, hc⟩
    obtain ⟨S⟩ := ss_of_ad hm hn A.P A.Q A.hamP A.hamQ A.disj hpos (nc _ A.hamP) (nc _ A.hamQ)
    exact lift m n l S hl
-- ==== T END ====

end A2203

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11017.main := A2203.main_final
