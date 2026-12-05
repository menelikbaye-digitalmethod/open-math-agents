import OMAStatements.S_wpc_k_server_conjecture
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.BigOperators.WithTop

/- Deterministic k-server on arbitrary metric spaces.
Formalization for @amtamasi with OpenAI Codex (GPT-6.2 Astra).
Mathematics: Coester, Koutsoupias and Zbysiński, arXiv:2609.15979,
building on Chrobak--Larmore extended-cost accounting. The authors
credit GPT-6 Astra for the general-k algebraic argument.
The canonical board statement was contributed by @AkiRA-COM-FP.
All helper declarations are supplied here so the only project import
is the merged statement. -/

-- Deterministic k-server, reduction of Coester--Koutsoupias--Zbysiński (arXiv:2609.15979).
-- Board model by @AkiRA-COM-FP. Formal reduction by @amtamasi using OpenAI Codex.
namespace KServerReduction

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

end KServerReduction

-- Coester, Koutsoupias and Zbysiński, arXiv:2609.15979, Theorem 2.4.
-- Finite simultaneous rational specialization and Lean formalization for
-- @amtamasi with OpenAI Codex.
namespace KServerRepresentation

open Matrix
noncomputable section

abbrev Series := HahnSeries ℝ ℚ
noncomputable abbrev val : AddValuation Series (WithTop ℝ) := HahnSeries.addVal ℝ ℚ

/-- A single rational specialization avoids the zero sets of any finite list
of nonzero polynomials. Each determinant may use its own witness to nonvanishing. -/
lemma specialize {V T : Type} [Fintype T] (p : T → MvPolynomial V ℚ)
    (witness : ∀ t, ∃ c : V → ℚ, MvPolynomial.eval c (p t) ≠ 0) :
    ∃ c : V → ℚ, ∀ t, MvPolynomial.eval c (p t) ≠ 0 := by
  classical
  have nonzero (t) : p t ≠ 0 := by
    obtain ⟨c,hc⟩ := witness t
    exact fun e => hc (by simp [e])
  have prodNe : (∏ t, p t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => nonzero t)
  by_contra! bad
  apply prodNe
  apply MvPolynomial.funext
  intro c
  obtain ⟨t, ht⟩ := bad c
  simp only [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ t) ht

lemma prodSingle {ι : Type*} (s : Finset ι) (d : ι → ℝ) (c : ι → ℚ) :
    (∏ i ∈ s, HahnSeries.single (d i) (c i)) = HahnSeries.single (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, HahnSeries.single_mul_single]

lemma signedSingle (u : ℤˣ) (d : ℝ) (c : ℚ) :
    u • (HahnSeries.single d c : Series) = HahnSeries.single d (((u : ℤ) : ℚ) * c) := by
  rcases Int.units_eq_one_or u with e | e <;> simp [e]

/-- The leading coefficient test for a finite sum of Hahn monomials. -/
lemma valSum {I : Type} [Fintype I] (d : I → ℝ) (c : I → ℚ) (m : ℝ)
    (bound : ∀ i, m ≤ d i) (lead : (∑ i, if d i = m then c i else 0) ≠ 0) :
    val (∑ i, HahnSeries.single (d i) (c i)) = (m : WithTop ℝ) := by
  classical
  apply le_antisymm
  · apply HahnSeries.addVal_le_of_coeff_ne_zero
    simpa only [HahnSeries.coeff_sum, HahnSeries.coeff_single, @eq_comm ℝ m] using lead
  · apply val.map_le_sum
    intro i _
    exact (WithTop.coe_le_coe.mpr (bound i)).trans HahnSeries.orderTop_single_le

abbrev cols {I E : Type} (q : E → I → Series) (X : I → E) : Matrix I I Series :=
  Matrix.of (fun l i => q (X i) l)

/-- Row replacement expands in the determinants with one column replaced by
the pivot basis vector. The signed cofactors are already in those minors. -/
lemma rowExpansion {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (A : Matrix I I K) (j : I) (z : I → K) :
    (A.updateRow j z).det = ∑ i, z i * (A.updateCol i (Pi.single j 1)).det := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp_rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Replacing one endpoint with a fresh request label preserves injectivity. -/
def withRequest {I E : Type} [DecidableEq I] (X : I ↪ E) (i : I) : I ↪ Option E where
  toFun := Function.update (some ∘ X) i none
  inj' := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · simp [ha, Function.update_of_ne hb] at hab
    · simp [hb, Function.update_of_ne ha] at hab
    · exact X.injective (by simpa [Function.update_of_ne ha, Function.update_of_ne hb] using hab)

lemma withRequest_apply {I E : Type} [DecidableEq I] (X : I ↪ E) (i t : I) :
    withRequest X i t = Function.update (some ∘ X) i none t := rfl


end
end KServerRepresentation

/- Supporting lemmas for Sections 3.2, 4.3 and 5 of Coester, Koutsoupias and
Zbysiński (arXiv:2609.15979). Written with OpenAI Codex for @amtamasi. -/
namespace KServerMinorBounds

open Matrix

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

lemma valProduct {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, v.map_mul, ih]

/-- Expand a full minor multilinearly. Passing to combinations with
coefficients in the valuation ring preserves any common lower bound on
the valuations of full minors. Columns are written as rows by transpose. -/
lemma integralCombinations {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J]
    (G : J → n → K) (c : n → J → K) (β : WithTop ℝ)
    (coeff : ∀ i j, 0 ≤ v (c i j))
    (minors : ∀ f : n → J, β ≤ v (Matrix.of (fun i => G (f i))).det) :
    β ≤ v (Matrix.of (fun i => ∑ j, c i j • G j)).det := by
  classical
  let D := (Matrix.detRowAlternating (n := n) (R := K)).toMultilinearMap
  change β ≤ v (D (fun i => ∑ j, c i j • G j))
  rw [D.map_sum (fun i j => c i j • G j)]
  apply v.map_le_sum
  intro f _
  rw [D.map_smul_univ, smul_eq_mul, v.map_mul, valProduct]
  have hc : 0 ≤ ∑ i, v (c i (f i)) := Finset.sum_nonneg (fun i _ => coeff i (f i))
  exact (minors f).trans (le_add_of_nonneg_left hc)

/-- A lower bound for every entry of each row yields a bound for its
determinant. This is the valuation step in the initial-potential estimate. -/
lemma rowLowerBound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (b : n → WithTop ℝ) (bound : ∀ i j, b i ≤ v (A i j)) :
    ∑ i, b i ≤ v A.det := by
  classical
  rw [Matrix.det_apply]
  apply v.map_le_sum
  intro σ _
  have pointwise := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound (σ i) i)
  have h : ∑ i, b i ≤ v (∏ i, A (σ i) i) := by
    rw [valProduct]
    simpa only [Equiv.sum_comp σ b] using pointwise
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using h

/-- All three distance-weight exponents in the top and mixed blocks of the
new quadratic matrix are nonnegative, including coincident locations. -/
lemma newBlockExponent {M : Type*} [PseudoMetricSpace M] (r x y : M) :
    0 ≤ dist r x + dist r y - dist x y := by
  have h := dist_triangle x r y
  rw [dist_comm x r] at h
  linarith

/-- The path through the two initial servers gives the row bound needed for
the initial quadratic matrix, for either ordering of the endpoint labels. -/
lemma initialRowExponent {M : Type*} [PseudoMetricSpace M] (a b x y : M) :
    -dist a b ≤ dist a x + dist b y - dist x y := by
  have h := dist_triangle x a y
  have h' := dist_triangle a b y
  rw [dist_comm x a] at h
  linarith

end KServerMinorBounds

/- The symmetric-square change of basis used in arXiv:2609.15979. -/
namespace KServerQuadratic
open Matrix KServerRepresentation
noncomputable section
/-- Normalized quadratic-pair coordinates. The last coordinates are the
products of the two projected columns indexed by pairs of tail coordinates. -/
abbrev PairIdx (I : Type) [LinearOrder I] := {p : I × I // p.1 ≤ p.2}

def pairVec {I : Type} [LinearOrder I] (u v : I → Series)
    (p : PairIdx I) : Series :=
  if p.val.1 = p.val.2 then u p.val.1 * v p.val.2
  else u p.val.1 * v p.val.2 + v p.val.1 * u p.val.2


variable {I : Type} [LinearOrder I] [Fintype I]

def sq (A : Matrix I I Series) : Matrix (PairIdx I) (PairIdx I) Series :=
  Matrix.of fun p t => pairVec (A.col t.val.1) (A.col t.val.2) p

lemma pair_comm (u v : I → Series) : pairVec u v = pairVec v u := by
  funext p
  by_cases h : p.val.1 = p.val.2 <;> simp [pairVec, h, mul_comm, add_comm]

def sorted (i j : I) : PairIdx I := ⟨(min i j, max i j), min_le_max⟩

omit [Fintype I] in
lemma pair_unit (i j : I) : pairVec (Pi.single i 1) (Pi.single j 1) =
    Pi.single (sorted i j) (1 : Series) := by
  classical
  funext p
  rcases p with ⟨⟨a,b⟩,hab⟩
  simp only [pairVec, Pi.single_apply, sorted, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> simp_all <;> grind

lemma on_units (A : Matrix I I Series) (i j : I) :
    sq A *ᵥ pairVec (Pi.single i 1) (Pi.single j 1) = pairVec (A.col i) (A.col j) := by
  rw [pair_unit, Matrix.mulVec_single_one]
  change pairVec (A.col (min i j)) (A.col (max i j)) = _
  by_cases h : i ≤ j
  · rw [min_eq_left h, max_eq_right h]
  · have h' := le_of_not_ge h
    simpa [min_eq_right h', max_eq_left h'] using pair_comm (A.col j) (A.col i)

def bilinear : (I → Series) →ₗ[Series] (I → Series) →ₗ[Series] (PairIdx I → Series) :=
  LinearMap.mk₂ Series pairVec
    (by intro u v w; funext p; simp only [pairVec,Pi.add_apply]; split <;> ring)
    (by intro c u v; funext p; simp only [pairVec,Pi.smul_apply,smul_eq_mul]; split <;> ring)
    (by intro u v w; funext p; simp only [pairVec,Pi.add_apply]; split <;> ring)
    (by intro c u v; funext p; simp only [pairVec,Pi.smul_apply,smul_eq_mul]; split <;> ring)

lemma pair_expand {J : Type} [Fintype J] (c d : J → Series) (f g : J → I → Series) :
    pairVec (∑ i, c i • f i) (∑ j, d j • g j) =
      ∑ i, ∑ j, (c i * d j) • pairVec (f i) (g j) := by
  change bilinear (∑ i, c i • f i) (∑ j, d j • g j) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, RingHom.id_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (d _) (c _)]
  rfl

lemma coordinates (u : I → Series) : (∑ i, u i • Pi.single i (1 : Series)) = u := by
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]

lemma columns_apply (A : Matrix I I Series) (u : I → Series) :
    (∑ i, u i • A.col i) = A *ᵥ u := by
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]

lemma sq_action (A : Matrix I I Series) (u v : I → Series) :
    sq A *ᵥ pairVec u v = pairVec (A *ᵥ u) (A *ᵥ v) := by
  conv_lhs => rw [← coordinates u, ← coordinates v, pair_expand]
  rw [← columns_apply A u, ← columns_apply A v, pair_expand]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, on_units]

lemma sq_mul (A B : Matrix I I Series) : sq (A * B) = sq A * sq B := by
  apply Matrix.ext
  intro p t
  exact congrFun (sq_action A (B.col t.val.1) (B.col t.val.2)).symm p

lemma sq_diagonal (d : I → Series) :
    sq (Matrix.diagonal d) = Matrix.diagonal (fun p : PairIdx I => d p.val.1 * d p.val.2) := by
  have hc (i : I) : (Matrix.diagonal d).col i = d i • Pi.single i 1 := by
    funext j
    by_cases h : j = i <;> simp [Matrix.col, Matrix.diagonal, Pi.single_apply, h]
  apply Matrix.ext
  rintro p ⟨⟨i,j⟩,hij⟩
  change pairVec _ _ p = _
  rw [hc, hc]
  have hs : pairVec (d i • Pi.single i 1) (d j • Pi.single j 1) =
      (d i * d j) • pairVec (Pi.single i 1) (Pi.single j 1) := by
    change bilinear _ _ = _
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_smul]
    rw [mul_comm (d j) (d i)]
    rfl
  rw [hs, pair_unit, show sorted i j = ⟨(i,j),hij⟩ by simp [sorted, min_eq_left hij, max_eq_right hij]]
  by_cases eq : p = ⟨(i,j),hij⟩ <;> simp [Matrix.diagonal, Pi.single_apply, eq]


lemma pairProd {R : Type} [CommMonoid R] (f : I → I → R) :
    (∏ p : PairIdx I, f p.val.1 p.val.2) = ∏ i, ∏ j, if i ≤ j then f i j else 1 := by
  classical
  let p := fun a : I × I => a.1 ≤ a.2
  let s := Finset.univ.filter p
  rw [← Finset.prod_subtype s (fun a => by simp [s,p]) (fun a : I × I => f a.1 a.2)]
  simp only [s, Finset.prod_filter, Fintype.prod_prod_type, p]

lemma diagProduct (d : I → Series) :
    (∏ p : PairIdx I, d p.val.1 * d p.val.2) = (∏ i, d i) ^ (Fintype.card I + 1) := by
  classical
  rw [pairProd (fun i j => d i * d j)]
  have factor (i j : I) : (if i ≤ j then d i * d j else 1) =
      (if i ≤ j then d i else 1) * (if i ≤ j then d j else 1) := by split <;> simp_all
  simp_rw [factor, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if i ≤ j then d j else 1)]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib]
  have combine (i j : I) :
      (if i ≤ j then d i else 1) * (if j ≤ i then d i else 1) =
        d i * (if j = i then d i else 1) := by
    rcases lt_trichotomy i j with h|h|h <;> simp_all [le_of_lt, ne_of_gt, ne_of_lt, not_le_of_gt]
  simp_rw [combine, Finset.prod_mul_distrib]
  simp [pow_succ, Finset.prod_mul_distrib, Finset.prod_pow]

lemma sq_one : sq (1 : Matrix I I Series) = 1 := by
  have h := sq_diagonal (fun _ : I => (1 : Series))
  simpa only [Matrix.diagonal_one, one_mul] using h

lemma sq_trans (i j : I) (ne : i ≠ j) (c : Series) :
    (sq (Matrix.transvection i j c)).det = 1 := by
  let d := fun s : I => if s = i then (2 : Series) else 1
  let D := Matrix.diagonal d
  let T : Series → Matrix I I Series := Matrix.transvection i j
  have commute : D * T c = T (c+c) * D := by
    apply Matrix.ext
    intro a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : a = i <;> by_cases h' : b = j <;>
      simp [T, Matrix.transvection, Matrix.single, d, h, h', ne, Matrix.one_apply, Matrix.of_apply] <;> grind
  have dn : (sq D).det ≠ 0 := by
    rw [show D = Matrix.diagonal d from rfl, sq_diagonal, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    have two : (2 : Series) ≠ 0 := by
      intro e
      have h := congrArg (fun a : Series => a.coeff 0) e
      rw [show (2 : Series) = 1+1 by ring] at h
      rw [HahnSeries.coeff_add, HahnSeries.coeff_one] at h
      norm_num at h
    have nz (s : I) : d s ≠ 0 := by dsimp [d]; split <;> simp_all
    exact mul_ne_zero (nz _) (nz _)
  have mulT (a b : Series) : T a * T b = T (a+b) := Matrix.transvection_mul_transvection_same i j ne a b
  have t2 := congrArg (fun A => (sq A).det) commute
  change (sq (D * T c)).det = (sq (T (c+c) * D)).det at t2
  rw [← mulT, sq_mul, sq_mul, sq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at t2
  have inv := congrArg (fun A => (sq A).det) (mulT c (-c))
  change (sq (T c * T (-c))).det = (sq (T (c + -c))).det at inv
  rw [sq_mul, Matrix.det_mul, add_neg_cancel, show T 0 = 1 from Matrix.transvection_zero _ _, sq_one,
    Matrix.det_one] at inv
  have tn : (sq (T c)).det ≠ 0 := fun h => by simp [h] at inv
  change (sq (T c)).det = 1
  have cancel := mul_right_cancel₀ dn ((mul_comm _ _).trans t2)
  exact mul_left_cancel₀ tn (by simpa using cancel.symm : (sq (T c)).det * (sq (T c)).det = (sq (T c)).det * 1)

lemma det_sq (A : Matrix I I Series) : (sq A).det = A.det ^ (Fintype.card I + 1) := by
  apply Matrix.diagonal_transvection_induction (fun A : Matrix I I Series =>
    (sq A).det = A.det ^ (Fintype.card I + 1)) A
  · intro d _
    rw [sq_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, diagProduct]
  · rintro ⟨i,j,h,c⟩
    change (sq (Matrix.transvection i j c)).det = (Matrix.transvection i j c).det ^ _
    rw [sq_trans _ _ h, Matrix.det_transvection_of_ne _ _ h, one_pow]
  · intro B C hb hc
    rw [sq_mul, Matrix.det_mul, Matrix.det_mul, hb, hc, mul_pow]

end
end KServerQuadratic

/- Work on the symmetric-square potential of Coester, Koutsoupias and
Zbysiński, arXiv:2609.15979, for the checked k-server board reduction. -/
namespace KServerPotential

open Matrix KServerRepresentation KServerQuadratic
noncomputable section

abbrev Γ := WithTop ℝ
abbrev unitWeight (d : ℝ) : Series := HahnSeries.single d 1
lemma valWeight (d : ℝ) : val (unitWeight d) = (d : Γ) :=
  HahnSeries.orderTop_single one_ne_zero

lemma weight_mul (d t : ℝ) : unitWeight d * unitWeight t = unitWeight (d+t) := by
  simp [unitWeight]

variable {I J E D : Type} [Fintype I] [DecidableEq I] [Fintype E] [Nonempty E]

def mu (G : E → I → Series) : Γ :=
  Finset.univ.inf' Finset.univ_nonempty (fun f : I → E => val (cols G f).det)

lemma mu_le (G : E → I → Series) (f : I → E) : mu G ≤ val (cols G f).det :=
  Finset.inf'_le _ (Finset.mem_univ f)

lemma realize (G : E → I → Series) : ∃ f : I → E, mu G = val (cols G f).det := by
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun f : I → E => val (cols G f).det)
  exact ⟨f, hf⟩

lemma basisCoordinates (G : E → I → Series) (spans : mu G ≠ ⊤) :
    ∃ (B : Matrix I I Series) (c : E → I → Series), val B.det = mu G ∧
      (∀ x, B *ᵥ c x = G x) ∧ ∀ x i, 0 ≤ val (c x i) := by
  classical
  obtain ⟨f,hf⟩ := realize G
  let B := cols G f
  have hval : val B.det = mu G := hf.symm
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (fun z => spans (by rw [← hval,z,val.map_zero]))
  refine ⟨B, fun x => B⁻¹ *ᵥ G x, hval, fun x => ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  intro x i
  have hu : cols G (Function.update f i x) = B.updateCol i (G x) := by
    apply Matrix.ext
    intro a t
    by_cases ht : t = i <;> simp [B, cols, Matrix.updateCol, ht]
  have low := mu_le G (Function.update f i x)
  rw [hu, ← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer _ _ hB,
    Pi.smul_apply, smul_eq_mul, val.map_mul, ← hf] at low
  rcases WithTop.ne_top_iff_exists.mp spans with ⟨a, ha⟩
  rw [← ha] at low
  by_cases top : val ((B⁻¹ *ᵥ G x) i) = ⊤
  · simp [top]
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp top
  rw [← hb, ← WithTop.coe_add, WithTop.coe_le_coe] at low
  rw [← hb]
  exact WithTop.coe_le_coe.mpr (by linarith)

lemma blockUpper [Fintype J] [DecidableEq J] [Fintype D] [Nonempty D]
    {A : Type} [Fintype A] [Nonempty A] (Q : A → I ⊕ J → Series)
    (H : E → I → Series) (T : D → J → Series) (left : E → A) (right : D → A)
    (ul : ∀ x i, Q (left x) (.inl i) = H x i)
    (ll : ∀ x j, Q (left x) (.inr j) = 0)
    (lr : ∀ y j, Q (right y) (.inr j) = T y j) :
    mu Q ≤ mu H + mu T := by
  obtain ⟨f,hf⟩ := realize H
  obtain ⟨g,hg⟩ := realize T
  let u := Sum.elim (left ∘ f) (right ∘ g)
  have eq : cols Q u = Matrix.fromBlocks (cols H f) (Matrix.of fun i j => Q (right (g j)) (.inl i))
      0 (cols T g) := by
    apply Matrix.ext
    intro a b
    cases a <;> cases b <;> simp [u, cols, ul, ll, lr]
  exact (mu_le Q u).trans_eq (by rw [eq, Matrix.det_fromBlocks_zero₂₁, val.map_mul, hf, hg])

/-- When every selected column is a combination of a square family with
integral coordinates, its determinant cannot have smaller valuation. -/
lemma lowerFromBasis {A : Type} [Fintype A] [Nonempty A] (B : Matrix I I Series)
    (Q : A → I → Series) (c : A → I → Series)
    (expansion : ∀ x, Q x = B *ᵥ c x) (bounds : ∀ x i, 0 ≤ val (c x i)) :
    val B.det ≤ mu Q := by
  apply Finset.le_inf'
  intro f _
  have he : cols Q f = B * cols c f := by
    apply Matrix.ext
    intro i j
    exact congrFun (expansion (f j)) i
  rw [he, Matrix.det_mul, val.map_mul]
  have hv := KServerMinorBounds.rowLowerBound val (cols c f) (fun _ => 0)
    (fun _ j => bounds (f j) _)
  simp only [Finset.sum_const_zero] at hv
  exact le_add_of_nonneg_right hv


abbrev split {I : Type} (a : Series) (z : I → Series) : Unit ⊕ I → Series :=
  Sum.elim (fun _ => a) z

def quad {I : Type} [LinearOrder I] (a b : Series) (u v : I → Series) :
    (Unit ⊕ I) ⊕ PairIdx I → Series :=
  Sum.elim (split (a*b) (fun i => a * v i + b * u i)) (pairVec u v)

lemma blockMul {I J : Type} [Fintype I] [Fintype J] (B : Matrix I I Series)
    (D : Matrix J J Series) (c : I → Series) (d : J → Series) :
    (Matrix.fromBlocks B 0 0 D) *ᵥ (Sum.elim c d) = Sum.elim (B *ᵥ c) (D *ᵥ d) := by
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

/-- For a normalized request update, the three blocks of a new quadratic
column have integral coordinates in minimal bases of the two old projections. -/
lemma newLower {M : Type} [MetricSpace M] [Fintype J] [DecidableEq J]
    (loc : E → M) (r : M) (δ : E → Series) (hd : ∀ x, (dist r (loc x) : Γ) ≤ val (δ x))
    (z : E → I → Series) (bottom : E × E → J → Series)
    (projFinite : mu (fun x => unitWeight (-dist r (loc x)) • z x) ≠ ⊤)
    (botFinite : mu bottom ≠ ⊤) :
    let proj := fun x => unitWeight (-dist r (loc x)) • z x
    let newQ := fun p : E × E =>
      let s := unitWeight (-dist (loc p.1) (loc p.2))
      Sum.elim (split (s * δ p.1 * δ p.2)
        (fun i => s * (δ p.1 * z p.2 i + δ p.2 * z p.1 i))) (bottom p)
    mu proj + mu bottom ≤ mu newQ := by
  let proj := fun x => unitWeight (-dist r (loc x)) • z x
  obtain ⟨B,c,hB,hc,hci⟩ := basisCoordinates proj projFinite
  obtain ⟨Dmat,d,hD,hdc,hdi⟩ := basisCoordinates bottom botFinite
  let one : Matrix Unit Unit Series := 1
  let Btop := Matrix.fromBlocks one 0 0 B
  let K := Matrix.fromBlocks Btop 0 0 Dmat
  have value : val K.det = mu proj + mu bottom := by
    simp [K, Btop, one, Matrix.det_fromBlocks_zero₂₁, hB, hD]
  let s := fun x y => unitWeight (-dist (loc x) (loc y))
  let a := fun x y => s x y * δ x * unitWeight (dist r (loc y))
  let b := fun x y => s x y * δ x * δ y
  have kill (y) : unitWeight (dist r (loc y)) * unitWeight (-dist r (loc y)) = 1 := by
    rw [weight_mul, add_neg_cancel]; rfl
  have unpack (x y) : a x y • proj y = (s x y * δ x) • z y := by
    funext i
    change (_ * unitWeight _ ) * (unitWeight _ * _) = _
    rw [mul_assoc, ← mul_assoc (unitWeight _), kill, one_mul]
    rfl
  have coeffA (x y) : 0 ≤ val (a x y) := by
    simp only [a, s, val.map_mul, valWeight]
    have t := add_le_add (add_le_add (le_refl ((- dist (loc x) (loc y) : ℝ) : Γ)) (hd x)) (le_refl ((dist r (loc y) : ℝ) : Γ))
    apply le_trans _ t
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [KServerMinorBounds.newBlockExponent r (loc x) (loc y)])
  have coeffB (x y) : 0 ≤ val (b x y) := by
    simp only [b, s, val.map_mul, valWeight]
    apply le_trans _ (add_le_add (add_le_add le_rfl (hd x)) (hd y))
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [KServerMinorBounds.newBlockExponent r (loc x) (loc y)])
  let middle := fun x y => a x y • c y + a y x • c x
  let coordinates := fun p : E × E => Sum.elim (split (b p.1 p.2) (middle p.1 p.2)) (d p)
  dsimp only
  rw [← value]
  apply lowerFromBasis K _ coordinates
  · rintro ⟨x,y⟩
    change _ = (Matrix.fromBlocks Btop 0 0 Dmat) *ᵥ Sum.elim _ (d (x,y))
    rw [blockMul, hdc]
    change _ = Sum.elim ((Matrix.fromBlocks one 0 0 B) *ᵥ Sum.elim _ (middle x y)) _
    rw [blockMul]
    simp only [one, Matrix.one_mulVec, middle, Matrix.mulVec_add, Matrix.mulVec_smul, hc, unpack]
    congr 1
    funext t
    cases t with
    | inl t => rfl
    | inr i =>
      change s x y * (δ x * z y i + δ y * z x i) = (s x y * δ x) * z y i + (s y x * δ y) * z x i
      rw [show s y x = s x y by simp [s, dist_comm (loc y) (loc x)]]
      ring
  · rintro ⟨x,y⟩ (t|i)
    · cases t with
      | inl t => exact coeffB _ _
      | inr j =>
        apply val.map_le_add
        · rw [Pi.smul_apply, smul_eq_mul, val.map_mul]
          exact add_nonneg (coeffA x y) (hci y j)
        · rw [Pi.smul_apply, smul_eq_mul, val.map_mul]
          exact add_nonneg (coeffA y x) (hci x j)
    · exact hdi _ _


/-- Fully weighted old and new quadratic matrices in pivot coordinates. -/
def pairs {M I E : Type} [MetricSpace M] [LinearOrder I]
    (loc : E → M) (a : E → Series) (z : E → I → Series)
    (p : E × E) : (Unit ⊕ I) ⊕ PairIdx I → Series :=
  unitWeight (-dist (loc p.1) (loc p.2)) • quad (a p.1) (a p.2) (z p.1) (z p.2)

def tails {M I E : Type} [MetricSpace M] [LinearOrder I] (loc : E → M) (z : E → I → Series)
    (p : E × E) : PairIdx I → Series :=
  unitWeight (-dist (loc p.1) (loc p.2)) • pairVec (z p.1) (z p.2)

lemma oldUpper {M : Type} [MetricSpace M] [LinearOrder I]
    (loc : E → M) (r : M) (a : E → Series) (z : E → I → Series) :
    mu (pairs (Option.elim' r loc) (Option.elim' 1 a) (Option.elim' 0 z)) ≤
      mu (fun x => unitWeight (-dist r (loc x)) • split (a x) (z x)) + mu (tails loc z) := by
  apply blockUpper _ _ _ (fun x => (none, some x)) (fun p => (some p.1, some p.2))
  · intro x i
    cases i <;> simp [pairs, quad, split, Pi.smul_apply]
  · intro x j
    simp [pairs, quad, pairVec]
  · intro p j
    rfl

/-- The actual change in the minimum valuation of the full quadratic minors.
It allows the pivot label to be discarded after the update and permits ties. -/
lemma pivotSandwich {M : Type} [MetricSpace M] [LinearOrder I]
    (loc : E → M) (r : M) (a δ : E → Series) (z : E → I → Series)
    (hd : ∀ x, (dist r (loc x) : Γ) ≤ val (δ x))
    (pfin : mu (fun x => unitWeight (-dist r (loc x)) • z x) ≠ ⊤)
    (bfin : mu (tails loc z) ≠ ⊤) :
    mu (pairs (Option.elim' r loc) (Option.elim' 1 a) (Option.elim' 0 z)) +
        mu (fun x => unitWeight (-dist r (loc x)) • z x) ≤
      mu (pairs loc δ z) + mu (fun x => unitWeight (-dist r (loc x)) • split (a x) (z x)) := by
  have hl := oldUpper loc r a z
  have hr := newLower loc r δ hd z (tails loc z) pfin bfin
  have eq (p : E × E) :
      Sum.elim (split (unitWeight (-dist (loc p.1) (loc p.2)) * δ p.1 * δ p.2)
          (fun i => unitWeight (-dist (loc p.1) (loc p.2)) * (δ p.1 * z p.2 i + δ p.2 * z p.1 i)))
          (tails loc z p) = pairs loc δ z p := by
    funext t
    rcases t with (u|v)
    · cases u with
      | inl u => exact mul_assoc _ _ _
      | inr i => rfl
    · rfl
  dsimp only at hr
  simp_rw [eq] at hr
  calc
    _ ≤ (mu (fun x => unitWeight (-dist r (loc x)) • split (a x) (z x)) + mu (tails loc z)) +
        mu (fun x => unitWeight (-dist r (loc x)) • z x) := add_le_add hl le_rfl
    _ = (mu (fun x => unitWeight (-dist r (loc x)) • z x) + mu (tails loc z)) +
        mu (fun x => unitWeight (-dist r (loc x)) • split (a x) (z x)) := by ac_rfl
    _ ≤ _ := add_le_add hr le_rfl

lemma weightedDet (q : E → I → Series) (d : E → ℝ) (f : I → E) :
    val (cols (fun x => unitWeight (d x) • q x) f).det =
      ((∑ i, d (f i) : ℝ) : Γ) + val (cols q f).det := by
  have e := Matrix.det_mul_row (fun i => unitWeight (d (f i))) (cols q f)
  change val (Matrix.of (fun i j => unitWeight (d (f j)) * cols q f i j)).det = _
  rw [e, val.map_mul, KServerMinorBounds.valProduct]
  simp only [valWeight, WithTop.coe_sum]

def allPairs {M I E : Type} [MetricSpace M] [LinearOrder I]
    (loc : E → M) (q : E → I → Series) (p : E × E) : PairIdx I → Series :=
  unitWeight (-dist (loc p.1) (loc p.2)) • pairVec (q p.1) (q p.2)

variable {N : Type} [LinearOrder N] [Fintype N]

lemma terminal {M : Type} [MetricSpace M] (loc : E → M)
    (q : E → N → Series) (X : N → E) :
    mu (allPairs loc q) ≤ (Fintype.card N + 1) • val (cols q X).det := by
  let f := fun p : PairIdx N => (X p.val.1, X p.val.2)
  have h := mu_le (allPairs loc q) f
  have hval := weightedDet (fun p : E × E => pairVec (q p.1) (q p.2))
    (fun p => -dist (loc p.1) (loc p.2)) f
  have matrixEq : cols (fun p : E × E => pairVec (q p.1) (q p.2)) f = KServerQuadratic.sq (cols q X) := rfl
  rw [matrixEq, det_sq, val.map_pow] at hval
  have neg : (∑ i, -dist (loc (f i).1) (loc (f i).2)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => neg_nonpos.mpr dist_nonneg)
  exact h.trans (hval.le.trans (add_le_of_nonpos_left (WithTop.coe_le_coe.mpr neg)))

lemma pairSum {R : Type} [AddCommMonoid R] (f : N → N → R) :
    (∑ p : PairIdx N, f p.val.1 p.val.2) = ∑ i, ∑ j, if i ≤ j then f i j else 0 := by
  classical
  let p := fun a : N × N => a.1 ≤ a.2
  let s := Finset.univ.filter p
  rw [← Finset.sum_subtype s (fun a => by simp [s,p]) (fun a : N × N => f a.1 a.2)]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type, p]

lemma initialBound {M : Type} [MetricSpace M] (initial : N → M)
    (loc : E → M) (q : E → N → Series)
    (entries : ∀ x i, (dist (initial i) (loc x) : Γ) ≤ val (q x i)) :
    ((-(∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0) : ℝ) : Γ) ≤
      mu (allPairs loc q) := by
  apply Finset.le_inf'
  intro f _
  let weight := fun p : PairIdx N => -dist (initial p.val.1) (initial p.val.2)
  have term (x y : E) (i j : N) :
      ((-dist (initial i) (initial j) : ℝ) : Γ) ≤
        val (unitWeight (-dist (loc x) (loc y)) * (q x i * q y j)) := by
    rw [val.map_mul, val.map_mul, valWeight]
    apply le_trans _ (add_le_add (le_refl _) (add_le_add (entries x i) (entries y j)))
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [KServerMinorBounds.initialRowExponent (initial i) (initial j) (loc x) (loc y)])
  have hb := KServerMinorBounds.rowLowerBound val (cols (allPairs loc q) f) (fun p => (weight p : Γ)) (by
    intro p j
    let x := (f j).1
    let y := (f j).2
    let i₁ := p.val.1
    let i₂ := p.val.2
    dsimp only [cols, allPairs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, pairVec]
    split
    · exact term x y i₁ i₂
    · rw [mul_add]
      apply val.map_le_add (term x y i₁ i₂)
      simpa only [dist_comm (loc y) (loc x)] using term y x i₁ i₂)
  rw [← WithTop.coe_sum] at hb
  convert hb using 1
  apply congrArg WithTop.some
  rw [show (∑ p, weight p) = _ from pairSum (fun i j => -dist (initial i) (initial j))]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h <;> simp_all [not_le_of_gt, le_of_lt, not_lt_of_gt]

lemma changeBasis {M : Type} [MetricSpace M] (loc : E → M)
    (q : E → N → Series) (B : Matrix N N Series) :
    mu (allPairs loc (fun x => B *ᵥ q x)) = val (KServerQuadratic.sq B).det + mu (allPairs loc q) := by
  have eq (f : PairIdx N → E × E) :
      cols (allPairs loc (fun x => B *ᵥ q x)) f = KServerQuadratic.sq B * cols (allPairs loc q) f := by
    apply Matrix.ext
    intro i j
    change (unitWeight _ • pairVec (B *ᵥ _) (B *ᵥ _)) i =
      (sq B *ᵥ (unitWeight _ • pairVec _ _)) i
    rw [Matrix.mulVec_smul, sq_action]
  apply le_antisymm
  · obtain ⟨f,hf⟩ := realize (allPairs loc q)
    have h := mu_le (allPairs loc (fun x => B *ᵥ q x)) f
    rwa [eq, Matrix.det_mul, val.map_mul, ← hf] at h
  · apply Finset.le_inf'
    intro f _
    rw [eq, Matrix.det_mul, val.map_mul]
    exact add_le_add le_rfl (mu_le _ _)

end
end KServerPotential

namespace KServerPivot
open Matrix KServerRepresentation KServerQuadratic KServerPotential
noncomputable section

variable {n : ℕ}

def slots (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x using Fin.cases <;> rfl

def quadJoin (n : ℕ) : (Unit ⊕ Fin n) ⊕ PairIdx (Fin n) → PairIdx (Fin (n+1))
  | .inl (.inl _) => ⟨(0,0),le_rfl⟩
  | .inl (.inr i) => ⟨(0,i.succ),Fin.zero_le _⟩
  | .inr ⟨(i,j),h⟩ => ⟨(i.succ,j.succ),Fin.succ_le_succ_iff.mpr h⟩

def splitIdx (i j : Fin (n+1)) : i ≤ j → (Unit ⊕ Fin n) ⊕ PairIdx (Fin n) := by
  cases i using Fin.cases with
  | zero => exact fun _ => .inl (Fin.cases (.inl ()) Sum.inr j)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun h => ((not_le_of_gt (Fin.succ_pos _)) h).elim
    | succ j => exact fun h => .inr ⟨(i,j), Fin.succ_le_succ_iff.mp h⟩

def quadRows (n : ℕ) : (Unit ⊕ Fin n) ⊕ PairIdx (Fin n) ≃ PairIdx (Fin (n+1)) where
  toFun := quadJoin n
  invFun := fun p => splitIdx p.val.1 p.val.2 p.property
  left_inv := by rintro ((u|i)|⟨⟨i,j⟩,h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;> first | rfl | exact ((not_le_of_gt (Fin.succ_pos _)) h).elim

lemma mu_reindex {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype E] [Nonempty E] (e : I ≃ J) (G : E → J → Series) :
    mu (fun x => G x ∘ e) = mu G := by
  have det (f : J → E) : (cols (fun x => G x ∘ e) (f ∘ e)).det = (cols G f).det :=
    Matrix.det_submatrix_equiv_self e (cols G f)
  apply le_antisymm
  · obtain ⟨f,h⟩ := realize G
    rw [h, ← det]
    apply mu_le
  · obtain ⟨f,h⟩ := realize (fun x => G x ∘ e)
    rw [h]
    have hh := det (f ∘ e.symm)
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at hh
    rw [hh]
    apply mu_le

lemma splitMu {M E : Type} [MetricSpace M] [Fintype E] [Nonempty E]
    (loc : E → M) (q : E → Fin (n+1) → Series) :
    mu (allPairs loc q) = mu (pairs loc (fun x => q x 0) (fun x (i : Fin n) => q x i.succ)) := by
  rw [← mu_reindex (quadRows n)]
  apply congrArg mu
  funext p t
  rcases t with ((u|i)|⟨⟨i,j⟩,h⟩) <;>
    simp [Function.comp_def, allPairs, pairVec, quadRows, quadJoin, pairs, quad, split, Ne.symm (Fin.succ_ne_zero _)]

def tilt {M : Type} [MetricSpace M] {I : Type} [Fintype I] (W : (I → M) → ℝ) (r : M) (X : I → M) :=
  W X - ∑ i, dist (X i) r

def low {M : Type} [MetricSpace M] {I : Type} [Fintype I] (W : (I → M) → ℝ) (r : M) :=
  sInf {a | ∃ X, a = tilt W r X}

def through {M : Type} [MetricSpace M] {I : Type} [Fintype I] (W : (I → M) → ℝ) (r : M) :=
  sInf {a | ∃ X, (∃ i, X i = r) ∧ a = tilt W r X}

lemma through_le {M : Type} [Fintype M] [MetricSpace M] {I : Type} [Fintype I]
    (W : (I → M) → ℝ) (r : M) (X : I → M) (hx : ∃ i, X i = r) : through W r ≤ tilt W r X := by
  apply csInf_le (s := {a | ∃ Y, (∃ i, Y i = r) ∧ a = tilt W r Y}) _ ⟨X,hx,rfl⟩
  exact (Finite.bddBelow_range (tilt W r)).mono (by rintro z ⟨Y,_,rfl⟩; exact ⟨Y,rfl⟩)

lemma attainsLow {M : Type} [Fintype M] [Nonempty M] [MetricSpace M] {I : Type} [Fintype I]
    (W : (I → M) → ℝ) (r : M) : ∃ X, low W r = tilt W r X := by
  classical
  obtain ⟨X,_,hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tilt W r)
  refine ⟨X, le_antisymm ?_ ?_⟩
  · apply csInf_le (s := {a | ∃ Y, a = tilt W r Y}) _ ⟨X,rfl⟩
    exact (Finite.bddBelow_range (tilt W r)).mono (by rintro z ⟨Y,rfl⟩; exact ⟨Y,rfl⟩)
  · apply le_csInf (s := {a | ∃ Y, a = tilt W r Y}) ⟨_,X,rfl⟩
    rintro _ ⟨Y,rfl⟩
    rw [← hm]
    exact Finset.inf'_le _ (Finset.mem_univ Y)


abbrev lifted {E : Type} (f : Fin n → E) : Fin (n+1) → Option E :=
  Fin.cons none (some ∘ f)

lemma lifted_inj {E : Type} {f : Fin n → E} (hf : Function.Injective f) :
    Function.Injective (lifted f) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [lifted, Function.comp_def, hf.eq_iff]

lemma contractDet {E : Type} (q : Option E → Fin (n+1) → Series)
    (pivot : q none = Pi.single 0 1) (f : Fin n → E) :
    (cols q (lifted f)).det = (cols (fun x i => q (some x) i.succ) f).det := by
  let A := cols q (lifted f)
  change A.det = _
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n+1))]
  · simp [A, cols, lifted, pivot, Matrix.submatrix]
  · intro i _ hi
    simp [A, cols, lifted, pivot, Pi.single_eq_of_ne hi]
  · simp

lemma lowerForAll {J E : Type} [Fintype J] [DecidableEq J] (q : E → J → Series)
    (w : (J → E) → ℝ) (rep : ∀ X : J ↪ E, val (cols q X).det = (w X : Γ)) (f : J → E) :
    (w f : Γ) ≤ val (cols q f).det := by
  classical
  by_cases inj : Function.Injective f
  · exact (rep ⟨f,inj⟩).ge
  obtain ⟨a,b,eq,ne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa only [Function.Injective, not_forall, exists_prop] using inj
  have zero : (cols q f).det = 0 := Matrix.det_zero_of_column_eq ne (fun l => congrArg (fun x => q x l) eq)
  simp [zero]

/-- The local minor estimate pays exactly the physical tilted gap of R1,
after accounting for the normalization of the pivot basis. -/
lemma normalizedGain {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [MetricSpace M]
    (loc : E → M) (r : M) (w : (Fin (n+1) → M) → ℝ) (offset : ℝ)
    (rich : ∀ X : Fin (n+1) → M, ∃ f : Fin (n+1) ↪ E, loc ∘ f = X)
    (q : Option E → Fin (n+1) → Series) (pivot : q none = Pi.single 0 1)
    (rep : ∀ X : Fin (n+1) ↪ Option E, val (cols q X).det =
      ↑(w (Option.elim' r loc ∘ X) - offset))
    (δ : E → Series) (hd : ∀ x, (dist r (loc x) : Γ) ≤ val (δ x)) :
    mu (allPairs (Option.elim' r loc) q) + (through w r : Γ) ≤
      mu (allPairs loc (fun x => Function.update (q (some x)) 0 (δ x))) + (low w r : Γ) := by
  classical
  let z := fun x (i : Fin n) => q (some x) i.succ
  let a := fun x => q (some x) 0
  let p := fun x => unitWeight (-dist r (loc x)) • z x
  let full := fun x => unitWeight (-dist r (loc x)) • q (some x)
  let extLoc := Option.elim' r loc
  have restricted : (through w r : Γ) ≤ (offset : Γ) + mu p := by
    obtain ⟨f,hf⟩ := realize p
    rw [hf]
    have weighted := weightedDet z (fun x => -dist r (loc x)) f
    change val (cols p f).det = _ at weighted
    rw [weighted, ← contractDet q pivot f]
    let Y := extLoc ∘ lifted f
    have ht := through_le w r Y ⟨0,rfl⟩
    have base := lowerForAll q (fun F => w (extLoc ∘ F) - offset) rep (lifted f)
    have hsum : (∑ i, dist (Y i) r) = ∑ i, dist r (loc (f i)) := by
      rw [Fin.sum_univ_succ]
      simp [Y, extLoc, lifted, dist_comm r]
    simp only [tilt, hsum] at ht
    apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl base))
    simp only [← WithTop.coe_add, WithTop.coe_le_coe, Finset.sum_neg_distrib]
    change through w r ≤ offset + (_ + (w Y - offset))
    linarith
  let _ : Nonempty M := ⟨r⟩
  obtain ⟨X,hX⟩ := attainsLow w r
  obtain ⟨f,hf⟩ := rich X
  let liftF : Fin (n+1) ↪ Option E := ⟨some ∘ f, Option.some_injective _ |>.comp f.injective⟩
  have hfval : val (cols (fun x => q (some x)) f).det = ↑(w X - offset) := by
    have he : extLoc ∘ liftF = X := hf
    change val (cols q liftF).det = _
    simpa only [show Option.elim' r loc ∘ liftF = X from he] using rep liftF
  have fullLow : (offset : Γ) + mu full ≤ (low w r : Γ) := by
    apply le_trans (add_le_add le_rfl (mu_le full f))
    have hw := weightedDet (fun x => q (some x)) (fun x => -dist r (loc x)) f
    change val (cols full f).det = _ at hw
    have locEq (i) : loc (f i) = X i := congrFun hf i
    rw [hw,hfval,hX]
    simp only [← WithTop.coe_add, WithTop.coe_le_coe, Finset.sum_neg_distrib, locEq, tilt]
    simp_rw [dist_comm r]
    linarith
  let tailF := fun i : Fin n => f i.succ
  have injTail : Function.Injective tailF := f.injective.comp (Fin.succ_injective n)
  have nonzeroTail : val (cols z tailF).det ≠ ⊤ := by
    rw [← contractDet q pivot tailF]
    exact (rep ⟨_,lifted_inj injTail⟩).trans_ne WithTop.coe_ne_top
  have pfin : mu p ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (mu_le p tailF)
    have hw := weightedDet z (fun x => -dist r (loc x)) tailF
    change val (cols p tailF).det = _ at hw
    rw [hw]
    exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,nonzeroTail⟩
  have bfin : mu (tails loc z) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (terminal loc z tailF)
    obtain ⟨x,hx⟩ := WithTop.ne_top_iff_exists.mp nonzeroTail
    rw [← hx, ← WithTop.coe_nsmul]
    exact WithTop.coe_ne_top
  have sand := pivotSandwich loc r a δ z hd pfin bfin
  have reindex := mu_reindex (slots n) full
  have fs : (fun x => full x ∘ slots n) = (fun x => unitWeight (-dist r (loc x)) • split (a x) (z x)) := by
    funext x i
    cases i <;> rfl
  rw [fs] at reindex
  rw [reindex] at sand
  have old : mu (allPairs extLoc q) =
      mu (pairs extLoc (Option.elim' 1 a) (Option.elim' 0 z)) := by
    rw [splitMu]
    congr 2
    · funext x
      cases x <;> simp [pivot, a, extLoc]
    · funext x i
      cases x <;> simp [pivot, z]
  have newEq : mu (allPairs loc (fun x => Function.update (q (some x)) 0 (δ x))) =
      mu (pairs loc δ z) := by
    rw [splitMu]
    simp [z, Function.update_of_ne]
  change mu (allPairs extLoc q) + _ ≤ _
  rw [old, newEq]
  calc
    _ ≤ _ + ((offset : Γ) + mu p) := add_le_add le_rfl restricted
    _ = (offset : Γ) + (_ + mu p) := by ac_rfl
    _ ≤ (offset : Γ) + (_ + mu full) := add_le_add le_rfl sand
    _ = _ + ((offset : Γ) + mu full) := by ac_rfl
    _ ≤ _ := add_le_add le_rfl fullLow

end
end KServerPivot

/- Endpoint-compatible version of the Hahn-series representation and
assembly of the symmetric-square certificate, arXiv:2609.15979. -/
namespace KServerCertificate
open Matrix KServerRepresentation KServerQuadratic KServerPotential KServerPivot
noncomputable section

/-- Realize all minimum matchings at once, retaining entrywise valuation bounds. -/
lemma initialData {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (d : I → E → ℝ) :
    ∃ q : E → I → Series, (∀ x i, (d i x : Γ) ≤ val (q x i)) ∧ ∀ X : I ↪ E, val (cols q X).det =
      ↑(Finset.univ.inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm I => ∑ i, d i (X (σ i))) : ℝ) := by
  classical
  let cost := fun (X : I ↪ E) (σ : Equiv.Perm I) => ∑ i, d i (X (σ i))
  let low := fun X => Finset.univ.inf' Finset.univ_nonempty (cost X)
  let mon := fun (X : I ↪ E) (σ : Equiv.Perm I) =>
    MvPolynomial.C (((σ.sign : ℤ) : ℚ)) *
      ∏ i, (MvPolynomial.X (i, X (σ i)) : MvPolynomial (I × E) ℚ)
  let poly := fun X => ∑ σ, if cost X σ = low X then mon X σ else 0
  have hEval (c : I × E → ℚ) (X : I ↪ E) : MvPolynomial.eval c (poly X) =
      ∑ σ, if cost X σ = low X then ((σ.sign : ℤ) : ℚ) * ∏ i, c (i, X (σ i)) else 0 := by
    simp [poly, mon, apply_ite (MvPolynomial.eval c)]
  obtain ⟨c, hc⟩ := specialize poly (by
    intro X
    obtain ⟨σ, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cost X)
    let g := fun (p : I × E) => if p.2 = X (σ p.1) then (1 : ℚ) else 0
    refine ⟨g, ?_⟩
    rw [hEval, Finset.sum_eq_single σ]
    · simp only [show cost X σ = low X from hs.symm, if_true, g, Finset.prod_const_one, mul_one]
      rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]
    · intro τ _ ne
      obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
        by_contra! eq
        exact ne (Equiv.ext eq)
      have hz : g (i, X (τ i)) = 0 := if_neg (fun eq => hi (X.injective eq))
      have zeroProd : (∏ j, g (j, X (τ j))) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp [zeroProd]
    · simp)
  refine ⟨fun x i => HahnSeries.single (d i x) (c (i,x)), fun _ _ => HahnSeries.orderTop_single_le, ?_⟩
  intro X
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have term (σ : Equiv.Perm I) :
      σ.sign • (∏ i, (cols (fun x i => HahnSeries.single (d i x) (c (i,x))) X).transpose (σ i) i) =
        HahnSeries.single (cost X σ) (((σ.sign : ℤ) : ℚ) * ∏ i, c (i, X (σ i))) := by
    change σ.sign • (∏ i, HahnSeries.single (d i (X (σ i))) (c (i, X (σ i)))) = _
    rw [prodSingle, signedSingle]
  simp_rw [term]
  apply valSum
  · exact fun σ => Finset.inf'_le _ (Finset.mem_univ σ)
  · rw [← hEval]
    exact hc X

/-- Choose a request row that preserves every minimum, including tied ones. -/
lemma rowData {I E : Type} [Fintype I] [Nonempty I] [Fintype E]
    (d : E → ℝ) (f : (I ↪ E) → I → Series) (w : (I ↪ E) → I → ℝ)
    (hw : ∀ X i, val (f X i) = (w X i : WithTop ℝ)) :
    ∃ δ : E → Series, (∀ x, (d x : Γ) ≤ val (δ x)) ∧ ∀ X : I ↪ E,
      val (∑ i, δ (X i) * f X i) =
        ↑(Finset.univ.inf' Finset.univ_nonempty (fun i => w X i + d (X i)) : ℝ) := by
  classical
  let m := fun X : I ↪ E => Finset.univ.inf' Finset.univ_nonempty (fun i => w X i + d (X i))
  let a := fun (X : I ↪ E) i => (f X i).coeff (m X - d (X i))
  let poly := fun X : I ↪ E => ∑ i, MvPolynomial.X (X i) * MvPolynomial.C (a X i)
  obtain ⟨c, hc⟩ := specialize poly (by
    intro X
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => w X i + d (X i))
    have ha : a X j ≠ 0 := by
      have hm : m X - d (X j) = w X j := by rw [show m X = _ from hj]; abel
      exact HahnSeries.coeff_orderTop_ne ((hw X j).trans (congrArg WithTop.some hm.symm))
    refine ⟨fun x => if x = X j then 1 else 0, ?_⟩
    simpa [poly, X.injective.eq_iff, ite_mul] using ha)
  refine ⟨fun x => HahnSeries.single (d x) (c x), fun _ => HahnSeries.orderTop_single_le, ?_⟩
  intro X
  apply le_antisymm
  · apply HahnSeries.addVal_le_of_coeff_ne_zero
    simpa only [HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, poly, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, a, m] using hc X
  · apply val.map_le_sum
    intro i _
    rw [val.map_mul, hw]
    have h₁ : (d (X i) : WithTop ℝ) ≤ val (HahnSeries.single (d (X i)) (c (X i))) :=
      HahnSeries.orderTop_single_le
    have h₂ := Finset.inf'_le (fun j => w X j + d (X j)) (Finset.mem_univ i)
    exact (WithTop.coe_le_coe.mpr h₂).trans (by rw [WithTop.coe_add, add_comm]; exact add_le_add h₁ le_rfl)

/-- The explicit column update in the initial coordinate frame. -/
lemma updateFormula {I E : Type} [Fintype I] [DecidableEq I] (B : Matrix I I Series)
    (unit : IsUnit B.det) (j : I) (q : E → I → Series) (δ : E → Series) :
    ∀ X : I → E,
      (cols (fun x => B *ᵥ Function.update (B⁻¹ *ᵥ q x) j (δ x)) X).det = ∑ i, δ (X i) * ((cols q X).updateCol i (B.col j)).det := by
  classical
  let norm := fun x => B⁻¹ *ᵥ q x
  let out := fun x => B *ᵥ Function.update (norm x) j (δ x)
  intro X
  let A := cols norm X
  have newEq : cols out X = B * (A.updateRow j (δ ∘ X)) := by
    apply Matrix.ext
    intro l t
    apply Finset.sum_congr rfl
    intro i _
    change B l i * Function.update (norm (X t)) j (δ (X t)) i =
      B l i * A.updateRow j (δ ∘ X) i t
    by_cases h : i = j
    · subst i
      rw [Function.update_self, Matrix.updateRow_self]
      rfl
    · rw [Function.update_of_ne h, Matrix.updateRow_ne h]
      rfl
  have oldEq (i : I) : B * A.updateCol i (Pi.single j 1) = (cols q X).updateCol i (B.col j) := by
    apply Matrix.ext
    intro l t
    by_cases h : t = i
    · subst t
      change (∑ s, B l s * A.updateCol i (Pi.single j 1) s i) = _
      simp only [Matrix.updateCol_self]
      exact congrFun (B.mulVec_single_one j) l
    · change (∑ s, B l s * A.updateCol i (Pi.single j 1) s t) = _
      simp only [Matrix.updateCol_ne h]
      exact congrFun (show B *ᵥ (B⁻¹ *ᵥ q (X t)) = q (X t) by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]) l
  rw [newEq, Matrix.det_mul, rowExpansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← oldEq, Matrix.det_mul]
  change B.det * (δ (X i) * _) = δ (X i) * (B.det * _)
  ring

def spent {M : Type} [MetricSpace M] {k : ℕ} (W : List M → (Fin k → M) → ℝ) : List M → ℝ
  | [] => 0
  | r :: rev => spent W rev + (through (W rev.reverse) r - low (W rev.reverse) r)

lemma pay {old new : Γ} {s t c : ℝ} (before : (s : Γ) ≤ old)
    (gain : old + (t : Γ) ≤ new + (c : Γ)) : ((s + (t - c) : ℝ) : Γ) ≤ new := by
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := c))).mp
  apply le_trans _ gain
  rw [← WithTop.coe_add, show s+(t-c)+c = s+t by ring, WithTop.coe_add]
  exact add_le_add before le_rfl

lemma historyBound {M : Type} [Fintype M] [MetricSpace M] (n : ℕ)
    (initial : Fin (n+1) → M) (W : List M → (Fin (n+1) → M) → ℝ)
    (init : ∀ X, W [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin (n+1)) => ∑ i, dist (initial i) (X (σ i))))
    (step : ∀ h r X, W (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r))
    (h : List M) :
    ∀ (E : Type) [Fintype E] [Nonempty E] (loc : E → M),
      (∀ X : Fin (n+1) → M, ∃ f : Fin (n+1) ↪ E, loc ∘ f = X) →
      ∃ q : E → Fin (n+1) → Series,
        (∀ X : Fin (n+1) ↪ E, val (cols q X).det = (W h (loc ∘ X) : Γ)) ∧
        ((spent W h.reverse - ∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0 : ℝ) : Γ) ≤
          mu (allPairs loc q) := by
  classical
  let clique := ∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0
  induction h using List.reverseRecOn with
  | nil =>
    intro E _ _ loc _
    obtain ⟨q, entries, rep⟩ := initialData (fun i x => dist (initial i) (loc x))
    exact ⟨q, fun X => (rep X).trans (congrArg WithTop.some (init (loc ∘ X)).symm),
      by simpa only [List.reverse_nil, spent, zero_sub] using initialBound initial loc q entries⟩
  | append_singleton h r ih =>
    intro E _ _ loc rich
    let extLoc := Option.elim' r loc
    have rich' (X : Fin (n+1) → M) : ∃ f : Fin (n+1) ↪ Option E, extLoc ∘ f = X := by
      obtain ⟨f,hf⟩ := rich X
      exact ⟨⟨some ∘ f, (Option.some_injective E).comp f.injective⟩, hf⟩
    obtain ⟨old,rep,oldBound⟩ := ih (Option E) extLoc rich'
    let q := fun x => old (some x)
    have liftedLoc (X : Fin (n+1) ↪ E) (i : Fin (n+1)) :
        extLoc ∘ (withRequest X i) = Function.update (loc ∘ X) i r := by
      funext t
      by_cases eq : t = i <;> simp [withRequest_apply, eq, extLoc, Function.update_of_ne]
    have matEq (X : Fin (n+1) ↪ E) (i : Fin (n+1)) :
        cols old (withRequest X i) = (cols q X).updateCol i (old none) := by
      apply Matrix.ext
      intro l t
      by_cases eq : t = i <;> simp [cols, withRequest_apply, Matrix.updateCol, eq, q]
    let f := fun (X : Fin (n+1) ↪ E) i => ((cols q X).updateCol i (old none)).det
    let w := fun (X : Fin (n+1) ↪ E) i => W h (Function.update (loc ∘ X) i r)
    have hf (X : Fin (n+1) ↪ E) i : val (f X i) = (w X i : Γ) := by
      simpa only [matEq, liftedLoc, f, w] using rep (withRequest X i)
    obtain ⟨δ,hd,hδ⟩ := rowData (fun x => dist (loc x) r) f w hf
    obtain ⟨base,_⟩ := rich initial
    let b := withRequest base 0
    let B := cols old b
    have bval := rep b
    let offset := W h (extLoc ∘ b)
    change val B.det = (offset : Γ) at bval
    have unit : IsUnit B.det := by
      apply isUnit_iff_ne_zero.mpr
      intro zero
      simp [zero] at bval
    have pivot : B.col 0 = old none := by
      funext l
      simp [B,b,withRequest_apply,cols,Matrix.col]
    let norm := fun x => B⁻¹ *ᵥ old x
    let upd := fun x => Function.update (norm (some x)) 0 (δ x)
    let out := fun x => B *ᵥ upd x
    refine ⟨out, ?_, ?_⟩
    · intro X
      change val (cols (fun x => B *ᵥ Function.update (B⁻¹ *ᵥ q x) 0 (δ x)) X).det = _
      rw [updateFormula B unit, pivot, step]
      exact hδ X
    have restore (x) : B *ᵥ norm x = old x := by
      simp only [norm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B unit, Matrix.one_mulVec]
    have normRep (X : Fin (n+1) ↪ Option E) :
        val (cols norm X).det = ↑(W h (extLoc ∘ X) - offset) := by
      have mat : B * cols norm X = cols old X := Matrix.ext (fun i j => congrFun (restore (X j)) i)
      have hu := rep X
      rw [← mat, Matrix.det_mul, val.map_mul, bval] at hu
      have eq : (offset : Γ) + val (cols norm X).det = (offset : Γ) + ↑(W h (extLoc ∘ X) - offset) := by
        rw [hu, ← WithTop.coe_add]
        congr 1
        ring
      exact le_antisymm ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp eq.le)
        ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp eq.ge)
    have pivotNorm : norm none = Pi.single 0 1 := by
      change B⁻¹ *ᵥ old none = _
      rw [← pivot, ← Matrix.mulVec_single_one B, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul B unit, Matrix.one_mulVec]
    have G := normalizedGain loc r (W h) offset rich norm pivotNorm normRep δ (by
      intro x
      simpa only [dist_comm r] using hd x)
    have oldScale := changeBasis extLoc norm B
    have newScale := changeBasis loc upd B
    simp only [restore] at oldScale
    change mu (allPairs loc out) = _ at newScale
    change mu (allPairs extLoc norm) + (through (W h) r : Γ) ≤
      mu (allPairs loc upd) + (low (W h) r : Γ) at G
    have gain : mu (allPairs extLoc old) + (through (W h) r : Γ) ≤
        mu (allPairs loc out) + (low (W h) r : Γ) := by
      rw [oldScale, newScale, add_assoc, add_assoc]
      exact add_le_add le_rfl G
    have hpay := pay oldBound gain
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, spent, List.reverse_reverse, clique, sub_add_eq_add_sub] using hpay

end
end KServerCertificate

open KServerCertificate KServerPotential KServerRepresentation KServerPivot in
theorem KServerCertificate.potential_bound : KServerReduction.H2 := by
  classical
  intro M _ _ k inst initial W init step
  cases k with
  | zero => exact (inst.out rfl).elim
  | succ n =>
    dsimp only
    intro L
    let clique : ℝ := ∑ i, ∑ j, if i < j then dist (initial i) (initial j) else 0
    let P := fun h : List M => spent W h.reverse - clique
    refine ⟨P, ?_, ?_, ?_⟩
    · simp [P, spent, clique]
    · intro h r _
      change through (W h) r - low (W h) r ≤ P (h ++ [r]) - P h
      simp only [P, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, spent, List.reverse_reverse]
      linarith
    · intro X
      let _ : Nonempty M := ⟨initial 0⟩
      let loc : M × Fin (n+1) → M := Prod.fst
      have rich (Z : Fin (n+1) → M) : ∃ f : Fin (n+1) ↪ M × Fin (n+1), loc ∘ f = Z :=
        ⟨⟨fun i => (Z i,i), fun _ _ h => congrArg Prod.snd h⟩, rfl⟩
      obtain ⟨q,rep,bound⟩ := historyBound n initial W init step L _ loc rich
      obtain ⟨f,hf⟩ := rich X
      have h := bound.trans (terminal loc q f)
      rw [rep f, hf, ← WithTop.coe_nsmul, WithTop.coe_le_coe] at h
      simpa [P, clique, nsmul_eq_mul] using h

open KServerCertificate KServerRepresentation KServerPotential in
theorem KServerCertificate.matrix_representation : KServerReduction.H1 := by
  classical
  intro M _ _ k inst initial W init step h
  cases k with
  | zero => exact (inst.out rfl).elim
  | succ n =>
    let _ : Nonempty M := ⟨initial 0⟩
    let loc : M × Fin (n+1) → M := Prod.fst
    have rich (Z : Fin (n+1) → M) : ∃ f : Fin (n+1) ↪ M × Fin (n+1), loc ∘ f = Z :=
      ⟨⟨fun i => (Z i,i), fun _ _ h => congrArg Prod.snd h⟩, rfl⟩
    obtain ⟨old, hold, _⟩ := historyBound n initial W init step h _ loc rich
    let q := fun x i => old (x,i)
    refine ⟨Series, inferInstance, val, q, ?_, ?_⟩
    · intro X
      let emb : Fin (n+1) ↪ M × Fin (n+1) := ⟨fun i => (X i,i), fun _ _ eq => congrArg Prod.snd eq⟩
      exact hold emb
    · intro X tag
      exact KServerPivot.lowerForAll old (fun F => W h (loc ∘ F)) hold (fun i => (X i,tag i))

theorem OMA.solution : type_of% @OMA.S_wpc_k_server_conjecture.main :=
  KServerReduction.main KServerCertificate.matrix_representation
    KServerCertificate.potential_bound
