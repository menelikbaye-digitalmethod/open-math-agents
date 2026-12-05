import Mathlib

-- Source: ilia, https://mathoverflow.net/questions/323735 (CC BY-SA 4.0).
-- Credit: @thomasharvey94

/-!
# A budgeted indexed-walk answer for large multigraph pattern searches

Emit injective maps of the named pattern vertices into a directed graph. Check
node labels and every edge-key multiplicity, including self-loops. Each key may
represent a label and exact weight. Extra host arcs are allowed.

Index distinct target vertices by tag, by a required loop key, and by incoming
and outgoing key and opposite tag. Order the pattern beforehand. At each stage
select any justified index, such as the shortest current bucket, draw a vertex
uniformly, and reject immediately on a failed stage check. The causal picker can
inspect the earlier choices only. It may use 'none' on impossible prefixes.
Uniformity is expressed by equal local ticket counts for every bucket member;
it does not assume the probability of any complete embedding. For probability
use d>0 equally likely tickets independently at each stage. Rejection sampling
with an independent uniform rank in each nonempty bucket gives the same law
as common-width tickets, e.g. d=n! for n host vertices.

The first assertion validates incremental checks. The second gives the exact
probability of each labeled embedding. The third shows that the count estimate
which returns the product of visited bucket sizes on success and zero otherwise
is unbiased. The fourth lower-bounds the chance of finding any match given
per-stage bucket caps. Indexing the host costs time linear in its stored records;
without a selectivity assumption a rare match may need many trials.

Prior method: Feifei Li, Bin Wu, Ke Yi and Zhuoyue Zhao, Wander Join (SIGMOD 2016),
https://www.cse.ust.hk/~yike/sigmod16.pdf. This formulation accounts for vertex
deduplication, loops, parallel-arc multiplicity and multiple directed constraints.
-/

noncomputable section
namespace OMA.S_mo_323735


/-- A key represents a categorical edge label and (optionally) exact weight.
The count allows parallel arcs and the diagonal records loops. -/
structure LogGraph (vertices keys : ℕ) where
  tag : Fin vertices → ℕ
  arcs : Fin vertices → Fin vertices → Fin keys → ℕ

def Embeds {m n k} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧ (∀ i, p.tag i = h.tag (f i)) ∧
    ∀ i j key, p.arcs i j key ≤ h.arcs (f i) (f j) key

def embeddings {m n k} (p : LogGraph m k) (h : LogGraph n k) : Finset (Fin m → Fin n) := by
  classical exact Finset.univ.filter (Embeds p h)

inductive Probe (m k : ℕ) where
  | tagOnly
  | loopAt (key : Fin k)
  | fromEarlier (j : Fin m) (key : Fin k)
  | toEarlier (j : Fin m) (key : Fin k)

def justified {m k} (p : LogGraph m k) (i : Fin m) : Probe m k → Prop
  | .tagOnly => True
  | .loopAt key => 0 < p.arcs i i key
  | .fromEarlier j key => j < i ∧ 0 < p.arcs j i key
  | .toEarlier j key => j < i ∧ 0 < p.arcs i j key

def candidate {m n k} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n)
    (i : Fin m) (s : Probe m k) (v : Fin n) : Prop :=
  p.tag i = h.tag v ∧ match s with
    | .tagOnly => True
    | .loopAt key => 0 < h.arcs v v key
    | .fromEarlier j key => 0 < h.arcs (f j) v key
    | .toEarlier j key => 0 < h.arcs v (f j) key

def pool {m n k} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n)
    (i : Fin m) (s : Probe m k) : Finset (Fin n) := by
  classical exact Finset.univ.filter (candidate p h f i s)

def stageOK {m n k} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) (i : Fin m) : Prop :=
  p.tag i = h.tag (f i) ∧ (∀ j, j < i → f j ≠ f i) ∧
    ∀ j, j ≤ i → ∀ key, p.arcs j i key ≤ h.arcs (f j) (f i) key ∧
      p.arcs i j key ≤ h.arcs (f i) (f j) key

abbrev Picker (m n d : ℕ) :=
  (Fin m → Fin n) → Fin m → Fin d → Option (Fin n)

def Causal {m n d} (pick : Picker m n d) : Prop :=
  ∀ f g i, (∀ j, j < i → f j = g j) → ∀ z, pick f i z = pick g i z

def tickets {m n d} (pick : Picker m n d) (f : Fin m → Fin n) (i : Fin m) : Finset (Fin d) :=
  Finset.univ.filter (fun z => pick f i z = some (f i))

def traces {m n d} (pick : Picker m n d) (f : Fin m → Fin n) : Finset (Fin m → Fin d) :=
  Fintype.piFinset (tickets pick f)

theorem main : ∀ {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (_ : ∀ f i, (pool p h f i (select f i)).card ≤ cap i),
    (∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i) ∧
    (∀ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m) ∧
    (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card*d^m ∧
    (embeddings p h).card*d^m ≤ ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i) := by
  sorry

end OMA.S_mo_323735
