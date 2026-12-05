import OMAStatements.S_wpc_k_server_conjecture
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Valuation.Basic

-- Deterministic k-server, reduction of Coester--Koutsoupias--Zbysiński (arXiv:2609.15979).
-- Board model by @AkiRA-COM-FP. Formal reduction by @amtamasi using OpenAI Codex.
namespace OMA.R_wpc_k_server_conjecture_R1

open OMA.S_wpc_k_server_conjecture

/-- Finite determinantal representation of an old work function (Theorem 2.4).
Slot tags provide enough copies of each physical point for concurrent servers.
Canonical tags attain the work value. Arbitrary tags give a lower bound on
the valuation of each mixed minor, including singular ones. -/
def H1 : Prop :=
  ∀ (M : Type) [Fintype M] [MetricSpace M] (k : ℕ) [NeZero k] (initial : Fin k → M)
    (W : List M → (Fin k → M) → ℝ),
    (∀ X, W [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (σ i)))) →
    (∀ h r X, W (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r)) →
    ∀ h, ∃ (K : Type) (_ : Field K) (v : AddValuation K (WithTop ℝ))
      (q : M → Fin k → Fin k → K),
      (∀ X, v (Matrix.of (fun l i => q (X i) i l)).det = (W h X : WithTop ℝ)) ∧
      ∀ X (tag : Fin k → Fin k), (W h X : WithTop ℝ) ≤
        v (Matrix.of (fun l i => q (X i) (tag i) l)).det

/-- The old and new symmetric-square minor bounds and the endpoint estimates.
The certificate may use the full finite trace, even though the policy cannot. -/
def H2 : Prop :=
  ∀ (M : Type) [Fintype M] [MetricSpace M] (k : ℕ) [NeZero k] (initial : Fin k → M)
    (W : List M → (Fin k → M) → ℝ),
    (∀ X, W [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (σ i)))) →
    (∀ h r X, W (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r)) →
    let gap := fun (h : List M) (r : M) =>
      let tilted := fun (X : Fin k → M) => W h X - ∑ i, dist (X i) r
      sInf {z | ∃ X, (∃ i, X i = r) ∧ z = tilted X} -
        sInf {z | ∃ X, z = tilted X}
    ∀ L : List M,
      ∃ P : List M → ℝ,
        -(∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0) ≤ P [] ∧
        (∀ h r, h ++ [r] <+: L → gap h r ≤ P (h ++ [r]) - P h) ∧
        ∀ X, P L ≤ ((k : ℝ) + 1) * W L X

/-- Replay a greedy choice from the prefix. This constructs one policy before
the request sequence is fixed, and retains the actual server-slot identities. -/
lemma replayPolicy {M : Type*} {k : ℕ} (initial : Fin k → M)
    (chooseSlot : List M → M → (Fin k → M) → Fin k) :
    ∃ (state : List M → Fin k → M) (online : List M → M → Fin k),
      state [] = initial ∧
      (∀ h r, online h r = chooseSlot h r (state h)) ∧
      ∀ h r, state (h ++ [r]) = Function.update (state h) (online h r) r := by
  let walk := fun (xs : List M) => xs.foldl
    (fun (p : List M × (Fin k → M)) r =>
      (p.1 ++ [r], Function.update p.2 (chooseSlot p.1 r p.2) r)) ([], initial)
  have hist (h : List M) : (walk h).1 = h := by
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h r ih => simpa [walk, List.foldl_append] using ih
  refine ⟨fun h => (walk h).2, fun h r => chooseSlot h r (walk h).2, rfl, fun _ _ => rfl, ?_⟩
  intro h r
  change (walk (h ++ [r])).2 = _
  simp only [walk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show (walk h).1 = h from hist h]

/-- Moving the same indexed slot in two configurations removes its old
discrepancy. This is the matching estimate needed for the offline comparator. -/
lemma transportSlot {M : Type*} [MetricSpace M] {k : ℕ} (Y X : Fin k → M) (i : Fin k) (r : M) :
    (∑ j, dist (Y j) (Function.update X i r j)) + dist (X i) r =
      dist (Y i) r + ∑ j, dist (Function.update Y i r j) (X j) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun j => dist (Y j) (Function.update X i r j))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => dist (Function.update Y i r j) (X j))
        (Finset.mem_univ i)]
  simp only [Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i, dist (Y j) (Function.update X i r j)) =
      ∑ j ∈ Finset.univ.erase i, dist (Function.update Y i r j) (X j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, dist_comm (X i) r]
  abel

/-- Any fixed rival yields an upper bound on the work value at any terminal
tuple, with the cost of aligning slots added. -/
lemma comparatorBound {M : Type*} [MetricSpace M] {k : ℕ}
    (W : List M → (Fin k → M) → ℝ)
    (step_le : ∀ h r X i, W (h ++ [r]) X ≤ W h (Function.update X i r) + dist (X i) r)
    (other : List M → M → Fin k) (L h : List M) (Y : Fin k → M) (paid : ℝ)
    (bound : ∀ X, W h X ≤ paid + ∑ j, dist (Y j) (X j)) :
    ∃ Z : Fin k → M, (∀ j, Z j ∈ Set.range Y ∨ Z j ∈ L) ∧
      W (h ++ L) Z ≤ paid + serveCost other Y h L := by
  induction L generalizing h Y paid with
  | nil => exact ⟨Y, fun j => Or.inl ⟨j, rfl⟩, by simpa [serveCost] using bound Y⟩
  | cons r tail ih =>
    let i := other h r
    obtain ⟨Z, hZ, hz⟩ := ih (h ++ [r]) (Function.update Y i r) (paid + dist (Y i) r) (by
      intro X
      have hs := step_le h r X i
      have hb := bound (Function.update X i r)
      have ht := transportSlot Y X i r
      linarith)
    refine ⟨Z, ?_, ?_⟩
    · intro j
      rcases hZ j with ⟨l, hl⟩ | hl
      · by_cases eq : l = i
        · subst l
          simp only [Function.update_self] at hl
          exact Or.inr (List.mem_cons.mpr (Or.inl hl.symm))
        · exact Or.inl ⟨l, by simpa [Function.update_of_ne eq] using hl⟩
      · exact Or.inr (List.mem_cons_of_mem r hl)
    · simpa [List.append_assoc, serveCost, i, add_assoc] using hz

/-- Sum the per-request debit along the actual board execution. -/
lemma accountRun {M : Type*} [MetricSpace M] {k : ℕ}
    (W : List M → (Fin k → M) → ℝ) (P : List M → ℝ) (L : List M)
    (S : Set M) (covers : ∀ x ∈ L, x ∈ S)
    (state : List M → Fin k → M) (online : List M → M → Fin k)
    (next : ∀ h r, state (h ++ [r]) = Function.update (state h) (online h r) r)
    (debit : ∀ h r, h ++ [r] <+: L → (∀ i, state h i ∈ S) →
      dist (state h (online h r)) r + W (h ++ [r]) (state (h ++ [r])) - W h (state h) ≤
        P (h ++ [r]) - P h)
    (rest h : List M) (whole : h ++ rest = L) (inside : ∀ i, state h i ∈ S) :
    (∀ i, state L i ∈ S) ∧
    serveCost online (state h) h rest + W L (state L) - W h (state h) ≤ P L - P h := by
  induction rest generalizing h with
  | nil =>
    simp only [List.append_nil] at whole
    subst L
    exact ⟨inside, by simp [serveCost]⟩
  | cons r tail ih =>
    have wh : (h ++ [r]) ++ tail = L := by simpa using whole
    have pre : h ++ [r] <+: L := ⟨tail, wh⟩
    have hr : r ∈ S := covers r (pre.mem (by simp))
    have di := debit h r pre inside
    obtain ⟨hi, hb⟩ := ih (h ++ [r]) wh (by
      intro j
      rw [next]
      by_cases e : j = online h r
      · simpa [e] using hr
      · simpa [Function.update_of_ne e] using inside j)
    refine ⟨hi, ?_⟩
    simp only [serveCost]
    rw [← next]
    linarith

open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The two-basis determinant identity in division-free form. -/
lemma detExchange (A B : Matrix n n R) (j : n) :
    A.det * B.det = ∑ i, (A.updateCol i (fun l => B l j)).det *
      (B.updateCol j (fun l => A l i)).det := by
  let b := fun l => B l j
  let c := A.cramer b
  have rel : (∑ i, c i • (fun l => A l i)) = A.det • b := by
    rw [← A.mulVec_cramer b]
    ext l
    simp [Matrix.mulVec, dotProduct, c, mul_comm, Finset.sum_apply, Pi.smul_apply]
  have applyRel := congrArg (fun x => B.cramer x j) rel
  have selfCol : B.cramer b j = B.det := by
    rw [Matrix.cramer_apply]
    apply congrArg Matrix.det
    ext a t
    by_cases eq : t = j <;> simp [Matrix.updateCol, eq, b]
  change B.cramer (∑ i, c i • (fun l => A l i)) j = B.cramer (A.det • b) j at applyRel
  rw [map_sum, map_smul] at applyRel
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, selfCol] at applyRel
  simpa only [c, b, Matrix.cramer_apply] using applyRel.symm


lemma valuedExchange {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (A B : Matrix n n K) (j : n) :
    ∃ i, v (A.updateCol i (fun l => B l j)).det + v (B.updateCol j (fun l => A l i)).det ≤
      v A.det + v B.det := by
  classical
  let f := fun i => (A.updateCol i (fun l => B l j)).det * (B.updateCol j (fun l => A l i)).det
  have ne : (Finset.univ : Finset n).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ne (fun i => v (f i))
  have h := v.map_le_sum (g := Finset.univ.inf' ne (fun t => v (f t))) (s := Finset.univ) (f := f) (fun t ht => Finset.inf'_le (fun t => v (f t)) ht)
  rw [hi, show (∑ i, f i) = A.det * B.det from (detExchange A B j).symm] at h
  exact ⟨i, by simpa only [f, v.map_mul] using h⟩

/-- Choose a server exchange between any two physical configurations. Equal
locations in different slots retain separate columns in the representation. -/
lemma physicalExchange {M : Type*} {k : ℕ} (w : (Fin k → M) → ℝ)
    {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (q : M → Fin k → Fin k → K)
    (basisVal : ∀ X, v (Matrix.of (fun l i => q (X i) i l)).det = (w X : WithTop ℝ))
    (mixedVal : ∀ X (tag : Fin k → Fin k), (w X : WithTop ℝ) ≤
      v (Matrix.of (fun l i => q (X i) (tag i) l)).det)
    (X Y : Fin k → M) (j : Fin k) :
    ∃ i, w (Function.update X i (Y j)) + w (Function.update Y j (X i)) ≤ w X + w Y := by
  let mat := fun (Z : Fin k → M) (tag : Fin k → Fin k) => Matrix.of (fun l t => q (Z t) (tag t) l)
  have swap (Z T : Fin k → M) (a b : Fin k) :
      (mat Z id).updateCol a (fun l => mat T id l b) =
      mat (Function.update Z a (T b)) (Function.update id a b) := by
    ext l t
    by_cases eq : t = a <;> simp [mat, Matrix.updateCol, eq]
  obtain ⟨i, hi⟩ := valuedExchange v (mat X id) (mat Y id) j
  rw [swap, swap] at hi
  have hx := mixedVal (Function.update X i (Y j)) (Function.update id i j)
  have hy := mixedVal (Function.update Y j (X i)) (Function.update id j i)
  have hb := (add_le_add hx hy).trans hi
  change _ ≤ v (Matrix.of (fun l t => q (X t) t l)).det +
      v (Matrix.of (fun l t => q (Y t) t l)).det at hb
  rw [basisVal, basisVal, ← WithTop.coe_add, ← WithTop.coe_add] at hb
  exact ⟨i, WithTop.coe_le_coe.mp hb⟩

/-- The work increment at any configuration is bounded by the difference
of the two tilted minima. This proves the content of Lemma 4.3 once the
old work values have determinantal representatives. -/
lemma tiltedIncrement {M : Type*} [Fintype M] [MetricSpace M] {k : ℕ} [NeZero k]
    (w : (Fin k → M) → ℝ) (r : M) (X : Fin k → M) (newWork : ℝ)
    (recLe : ∀ i, newWork ≤ w (Function.update X i r) + dist (X i) r)
    (exchange : ∀ Y : Fin k → M, ∀ j, ∃ i,
      w (Function.update X i (Y j)) + w (Function.update Y j (X i)) ≤ w X + w Y) :
    let tilted := fun (Z : Fin k → M) => w Z - ∑ t, dist (Z t) r
    newWork - w X ≤ sInf {z | ∃ Y, (∃ j, Y j = r) ∧ z = tilted Y} -
      sInf {z | ∃ Y, z = tilted Y} := by
  classical
  let tilt := fun (T : Fin k → M) => w T - ∑ t, dist (T t) r
  let U : Set ℝ := {z | ∃ Y, (∃ j, Y j = r) ∧ z = tilt Y}
  let V : Set ℝ := {z | ∃ Y, z = tilt Y}
  change newWork - w X ≤ sInf U - sInf V
  apply le_sub_iff_add_le.mpr
  have ne : U.Nonempty := ⟨tilt (fun _ => r), (fun _ => r), ⟨0, rfl⟩, rfl⟩
  apply le_csInf ne
  rintro z ⟨Y, ⟨j, hj⟩, rfl⟩
  obtain ⟨i, he⟩ := exchange Y j
  rw [hj] at he
  let Z := Function.update Y j (X i)
  have below : sInf V ≤ tilt Z := by
    apply csInf_le (s := V) _ (show tilt Z ∈ V from ⟨Z, rfl⟩)
    exact (Finite.bddBelow_range tilt).mono (by rintro z ⟨T,rfl⟩; exact ⟨T,rfl⟩)
  have sumDist : (∑ t, dist (Z t) r) = dist (X i) r + ∑ t, dist (Y t) r := by
    rw [← Finset.add_sum_erase Finset.univ (fun t => dist (Z t) r) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun t => dist (Y t) r) (Finset.mem_univ j)]
    simp only [Z, Function.update_self, hj, dist_self, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    simp [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  dsimp only [tilt] at below
  rw [sumDist] at below
  change w (Function.update X i r) + w Z ≤ _ at he
  change newWork - w X + sInf V ≤ w Y - ∑ t, dist (Y t) r
  linarith [recLe i]

/-- Transport just one trace and its initial positions to a finite metric in Type 0.
Only its amortization certificate sees the support chosen with hindsight. -/
lemma traceCertificate (one : H1) (many : H2) {M : Type*} [m : MetricSpace M]
    {k : ℕ} [NeZero k] (initial : Fin k → M) (W : List M → (Fin k → M) → ℝ)
    (w0 : ∀ X, W [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (σ i))))
    (wr : ∀ h r X, W (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r))
    (S : Set M) (fin : S.Finite) (si : ∀ i, initial i ∈ S)
    (L : List M) (sl : ∀ x ∈ L, x ∈ S) :
    ∃ P : List M → ℝ,
      -(∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0) ≤ P [] ∧
      (∀ h r, h ++ [r] <+: L → ∀ X : Fin k → M, (∀ i, X i ∈ S) →
        W (h ++ [r]) X - W h X ≤ P (h ++ [r]) - P h) ∧
      ∀ X : Fin k → M, (∀ i, X i ∈ S) → P L ≤ ((k : ℝ) + 1) * W L X := by
  classical
  let _ := fin.fintype
  let F := Fin (Fintype.card S)
  let e := Fintype.equivFin S
  let decode : F → M := fun i => (e.symm i).val
  have inj : Function.Injective decode := Subtype.val_injective.comp e.symm.injective
  let _ : MetricSpace F := MetricSpace.induced decode inj m
  let encode (x : M) : F := if h : x ∈ S then e ⟨x,h⟩ else e ⟨initial 0,si 0⟩
  have cancel (x) (hx : x ∈ S) : decode (encode x) = x := by simp [decode, encode, hx]
  have cfg (X : Fin k → M) (hx : ∀ i, X i ∈ S) : decode ∘ (encode ∘ X) = X :=
    funext (fun i => cancel _ (hx i))
  have hist (h : List M) (hx : ∀ x ∈ h, x ∈ S) : (h.map encode).map decode = h := by
    rw [List.map_map]
    calc
      _ = h.map id := List.map_congr_left (fun x hx' => cancel _ (hx _ hx'))
      _ = h := by simp
  let V := fun (h : List F) (X : Fin k → F) => W (h.map decode) (decode ∘ X)
  have vin (X : Fin k → F) : V [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k) => ∑ i, dist ((encode ∘ initial) i) (X (σ i))) := by
    change W [] (decode ∘ X) = Finset.univ.inf' _ (fun σ : Equiv.Perm (Fin k) =>
      ∑ i, dist (decode (encode (initial i))) (decode (X (σ i))))
    simp only [w0, cancel _ (si _), Function.comp_apply]
  have vnext (h : List F) (r : F) (X : Fin k → F) :
      V (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
        (fun i => V h (Function.update X i r) + dist (X i) r) := by
    change W ((h ++ [r]).map decode) (decode ∘ X) = Finset.univ.inf' _
      (fun i => W (h.map decode) (decode ∘ Function.update X i r) + dist (decode (X i)) (decode r))
    simp only [List.map_append, List.map_cons, List.map_nil, wr, Function.comp_update, Function.comp_apply]
  have rep := one F k (encode ∘ initial) V vin vnext
  obtain ⟨Q, q0, qstep, qend⟩ := many F k (encode ∘ initial) V vin vnext (L.map encode)
  refine ⟨fun h => Q (h.map encode), ?_, ?_, ?_⟩
  · change -(∑ i, ∑ j, if i < j then dist (decode (encode (initial i))) (decode (encode (initial j))) else 0) ≤ Q [] at q0
    simpa only [List.map_nil, cancel _ (si _)] using q0
  · intro h r pre X hx
    have pre' := pre.map encode
    simp only [List.map_append, List.map_cons, List.map_nil] at pre'
    obtain ⟨K, field, v, q, eqVal, lowVal⟩ := rep (h.map encode)
    let _ := field
    have step := tiltedIncrement (V (h.map encode)) (encode r) (encode ∘ X)
      (V (h.map encode ++ [encode r]) (encode ∘ X))
      (fun i => (vnext ..).le.trans (Finset.inf'_le _ (Finset.mem_univ i)))
      (physicalExchange _ v q eqVal lowVal (encode ∘ X))
    have b := step.trans (qstep _ _ pre')
    have hh := (List.prefix_append h [r]).trans pre
    simpa only [V, List.map_append, List.map_cons, List.map_nil, hist h (fun x hmem => sl x (hh.mem hmem)),
      cancel r (sl r (pre.mem (by simp))), cfg X hx] using b
  · intro X hx
    simpa only [V, hist L sl, cfg X hx] using qend (encode ∘ X)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_k_server_conjecture.main := by
  classical
  intro localBound certificate M _ k hk _ initial
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let start := fun (X : Fin k → M) => Finset.univ.inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (σ i)))
  let advance := fun (w : (Fin k → M) → ℝ) (r : M) (X : Fin k → M) =>
    Finset.univ.inf' Finset.univ_nonempty (fun i => w (Function.update X i r) + dist (X i) r)
  let W := fun (h : List M) => h.foldl advance start
  have initEq (X) : W [] X = start X := rfl
  have recEq (h r X) : W (h ++ [r]) X = advance (W h) r X := by simp [W, List.foldl_append]
  have upper (h r X i) : W (h ++ [r]) X ≤ W h (Function.update X i r) + dist (X i) r := by
    rw [recEq]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have argmin (h r X) : ∃ i, W (h ++ [r]) X = W h (Function.update X i r) + dist (X i) r := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r)
    exact ⟨i, (recEq h r X).trans hi⟩
  choose pick hpick using argmin
  obtain ⟨C, online, C0, pickEq, next⟩ := replayPolicy initial pick
  let A : ℝ := ∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0
  refine ⟨online, A, Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> simp [dist_nonneg])), ?_⟩
  intro L other
  let S : Set M := Set.range initial ∪ {x | x ∈ L}
  have fin : S.Finite := (Set.finite_range initial).union (List.finite_toSet L)
  have si (i) : initial i ∈ S := Or.inl ⟨i, rfl⟩
  have sl (x) (hx : x ∈ L) : x ∈ S := Or.inr hx
  obtain ⟨P, p0, delta, final⟩ := traceCertificate localBound certificate initial W
    initEq recEq S fin si L sl
  have initBound (X : Fin k → M) : W [] X ≤ 0 + ∑ j, dist (initial j) (X j) := by
    change start X ≤ _
    simpa only [zero_add, Equiv.refl_apply] using
      (Finset.inf'_le (fun σ : Equiv.Perm (Fin k) => ∑ j, dist (initial j) (X (σ j)))
        (Finset.mem_univ (Equiv.refl (Fin k))))
  have initZero : W [] (C []) ≤ 0 := by simpa [C0] using initBound initial
  obtain ⟨inC, debit⟩ := accountRun W P L S sl C online next (by
    intro h r pre inside
    have d := delta h r pre (C h) inside
    let i := online h r
    have move : W (h ++ [r]) (C h) = W h (C (h ++ [r])) + dist (C h i) r := by
      dsimp only [i]
      rw [next, pickEq]
      exact hpick h r (C h)
    have stay := upper h r (C (h ++ [r])) i
    have atR : C (h ++ [r]) i = r := by simp [next, i]
    have unch : Function.update (C (h ++ [r])) i r = C (h ++ [r]) := by
      exact (congrArg (Function.update (C (h ++ [r])) i) atR.symm).trans (Function.update_eq_self ..)
    rw [unch, atR, dist_self, add_zero] at stay
    change dist (C h i) r + _ - _ ≤ _
    linarith) L [] (by simp) (by simpa [C0] using si)
  obtain ⟨Z, inZ, otherBound⟩ := comparatorBound W upper other L [] initial 0 initBound
  have zS (j) : Z j ∈ S := inZ j
  simp only [List.nil_append, zero_add] at otherBound
  rw [C0] at debit
  rw [C0] at initZero
  change -A ≤ P [] at p0
  have cb := final _ inC
  have zb := final _ zS
  have nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  by_cases le : W L (C L) ≤ W L Z
  · have h := mul_le_mul_of_nonneg_left (le.trans otherBound) nonneg
    linarith
  · have h := mul_le_mul_of_nonneg_left otherBound nonneg
    linarith

end OMA.R_wpc_k_server_conjecture_R1
