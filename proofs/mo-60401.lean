import OMAStatements.S_mo_60401

/-!
Proof. `lc_k` fixes the edges at `k`, so it is an involution; for `i = j` take `m = 2`.
For `i ≠ j` take `m = 6`: for a fixed pair `x ≠ y` the six adjacencies among `x, y, i, j`
(`xy, xi, xj, yi, yj, ij`) evolve under `lc_i` and `lc_j` by explicit Boolean maps, and a finite
check (`decide`) shows that six rounds of `lc_i ∘ lc_j` return every consistent state to itself
(consistency records the coincidences of `x, y` with `i, j`).
-/

namespace OMA.P_mo_60401

open OMA.S_mo_60401

abbrev St := Bool × Bool × Bool × Bool × Bool × Bool

/-- Flags `x ≠ i, x ≠ j, y ≠ i, y ≠ j`. -/
abbrev Fl := Bool × Bool × Bool × Bool

def Fi (f : Fl) (b : St) : St :=
  match f, b with
  | (nxi, nxj, nyi, nyj), (xy, xi, xj, yi, yj, ij) =>
    (xor xy (xi && yi), nxi && xi, nxj && xor xj (xi && ij), nyi && yi,
      nyj && xor yj (yi && ij), ij)

def Fj (f : Fl) (b : St) : St :=
  match f, b with
  | (nxi, nxj, nyi, nyj), (xy, xi, xj, yi, yj, ij) =>
    (xor xy (xj && yj), nxi && xor xi (xj && ij), nxj && xj, nyi && xor yi (yj && ij),
      nyj && yj, ij)

def cons (f : Fl) (b : St) : Bool :=
  match f, b with
  | (nxi, nxj, nyi, nyj), (xy, xi, xj, yi, yj, ij) =>
    (nxi || (xi == false && xj == ij && xy == yi)) &&
    (nxj || (xj == false && xi == ij && xy == yj)) &&
    (nyi || (yi == false && yj == ij && xy == xi)) &&
    (nyj || (yj == false && yi == ij && xy == xj))

lemma six : ∀ f b, cons f b = true → (fun c => Fi f (Fj f c))^[6] b = b := by decide

open Classical in
noncomputable def st {n : ℕ} (i j x y : Fin n) (H : SimpleGraph (Fin n)) : St :=
  (decide (H.Adj x y), decide (H.Adj x i), decide (H.Adj x j), decide (H.Adj y i),
    decide (H.Adj y j), decide (H.Adj i j))

open Classical in
noncomputable def fl {n : ℕ} (i j x y : Fin n) : Fl :=
  (decide (x ≠ i), decide (x ≠ j), decide (y ≠ i), decide (y ≠ j))

open Classical in
lemma dec_lc {n : ℕ} (k u v : Fin n) (H : SimpleGraph (Fin n)) :
    decide ((lc k H).Adj u v) =
      (decide (u ≠ v) && xor (decide (H.Adj u v)) (decide (H.Adj u k) && decide (H.Adj v k))) := by
  by_cases h1 : u = v <;> by_cases h2 : H.Adj u v <;> by_cases h3 : H.Adj u k <;>
    by_cases h4 : H.Adj v k <;> simp [lc, h1, h2, h3, h4]

open Classical in
lemma st_lci {n : ℕ} (i j x y : Fin n) (hxy : x ≠ y) (hij : i ≠ j) (H : SimpleGraph (Fin n)) :
    st i j x y (lc i H) = Fi (fl i j x y) (st i j x y H) := by
  have e : decide (H.Adj j i) = decide (H.Adj i j) := by
    simp only [decide_eq_decide]; exact H.adj_comm j i
  simp only [st, fl, Fi, dec_lc, SimpleGraph.irrefl, decide_false, Bool.and_false,
    Bool.false_and, Bool.xor_false, decide_not, hxy, hij, ne_eq, not_false_eq_true,
    decide_true, Bool.true_and]
  rw [e]

lemma st_lcj {n : ℕ} (i j x y : Fin n) (hxy : x ≠ y) (hij : i ≠ j) (H : SimpleGraph (Fin n)) :
    st i j x y (lc j H) = Fj (fl i j x y) (st i j x y H) := by
  simp only [st, fl, Fj, dec_lc, SimpleGraph.irrefl, decide_false, Bool.and_false,
    Bool.false_and, Bool.xor_false, decide_not, hxy, hij, ne_eq, not_false_eq_true,
    decide_true, Bool.true_and]

lemma st_iter {n : ℕ} (i j x y : Fin n) (hxy : x ≠ y) (hij : i ≠ j) (G : SimpleGraph (Fin n))
    (m : ℕ) : st i j x y ((lc i ∘ lc j)^[m] G) =
      (fun c => Fi (fl i j x y) (Fj (fl i j x y) c))^[m] (st i j x y G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Function.comp_apply,
      st_lci i j x y hxy hij, st_lcj i j x y hxy hij]

lemma cons_st {n : ℕ} (i j x y : Fin n) (hxy : x ≠ y) (hij : i ≠ j) (G : SimpleGraph (Fin n)) :
    cons (fl i j x y) (st i j x y G) = true := by
  simp only [cons, st, fl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    decide_eq_false_iff_not, decide_eq_decide]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : x = i
    · subst h; right; exact ⟨⟨G.irrefl, Iff.rfl⟩, G.adj_comm _ _⟩
    · left; exact h
  · by_cases h : x = j
    · subst h; right; exact ⟨⟨G.irrefl, G.adj_comm _ _⟩, G.adj_comm _ _⟩
    · left; exact h
  · by_cases h : y = i
    · subst h; right; exact ⟨⟨G.irrefl, Iff.rfl⟩, Iff.rfl⟩
    · left; exact h
  · by_cases h : y = j
    · subst h; right; exact ⟨⟨G.irrefl, G.adj_comm _ _⟩, Iff.rfl⟩
    · left; exact h

lemma lc_lc {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) : lc k (lc k G) = G := by
  ext u v
  simp only [lc]
  by_cases h1 : u = v
  · simp [h1]
  · by_cases hu : u = k
    · subst hu; simp [h1]; simp only [Xor]; tauto
    · by_cases hv : v = k
      · subst hv; simp [h1]; simp only [Xor]; tauto
      · by_cases h2 : G.Adj u v <;> by_cases h3 : G.Adj u k <;> by_cases h4 : G.Adj v k <;>
          simp [h1, hu, hv, h2, h3, h4]

end OMA.P_mo_60401

open OMA.S_mo_60401 OMA.P_mo_60401 in
theorem OMA.solution : type_of% @OMA.S_mo_60401.main := by
  intro n i j
  by_cases hij : i = j
  · subst hij
    refine ⟨2, by simp, fun G => ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_id,
      Function.comp_apply, lc_lc]
    rfl
  · refine ⟨6, by simp, fun G => ?_⟩
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have h := st_iter i j x y hxy hij G 6
      rw [six _ _ (cons_st i j x y hxy hij G)] at h
      have h1 := congrArg Prod.fst h
      simp only [st, decide_eq_decide] at h1
      exact h1
