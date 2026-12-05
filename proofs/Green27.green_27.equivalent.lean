import FormalConjectures.GreensOpenProblems.«27»
import Mathlib

/-!
# An exact modular rank formula for Green's Problem 27

For a proposed size n, each unordered pair of indices u gives an integer row b(u) with
a 1 at each index, counted twice for a diagonal pair. The candidate matrices have at most
n rows chosen from the differences b(u) - b(v). Their rank is taken modulo p.

A matrix passes if each b(u) has another b(v) whose difference can be appended without
increasing the rank, and its kernel permits distinct coordinates. For p > n^2 the latter
test checks that each coordinate-difference row increases the rank. For smaller p an
alternating sum of powers of p counts the injective vectors in the kernel.

The outer sum and products count the length of the initial run of sizes with no passing
matrix, starting at size 2. The cutoff comes from the binary balanced seed construction in
Appendix B of Hou and Yang, arXiv:2610.09349. The result equals m(p) for every odd prime.

At a fixed size n there are at most n^4 candidate rows. For sufficiently large p, all
sizes below the cutoff use the rank-only test. Enumerating at most n rows at each size
and using Gaussian elimination therefore takes exp(O((log p)^2 log log p)) bit operations.
-/

open scoped Pointwise

namespace Green27Formula

open Function Submodule

lemma noUnique_iff_repair {G : Type*} [AddCommMonoid G] (A : Finset G) :
    HasNoUniqueRepresentation A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c + d = a + b ∧ s(c, d) ≠ s(a, b) := by
  classical
  unfold HasNoUniqueRepresentation
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h a ha b hb
    by_contra! hn
    apply h (a + b)
    exact ⟨(a, b), ha, hb, rfl, fun c hc d hd hcd ↦
      Sym2.eq_iff.mp (hn c hc d hd hcd)⟩
  · rintro h _ ⟨⟨a, b⟩, ha, hb, hsum, huniq⟩
    obtain ⟨c, hc, d, hd, hcd, hne⟩ := h a ha b hb
    exact hne (Sym2.eq_iff.mpr (huniq c hc d hd (hcd.trans hsum)))

lemma three_equal_repair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G}
    (hB : ∀ x ∈ B, ∃ u ∈ B, ∃ v ∈ B, u + v = x + x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x)
    {x y : G} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ c ∈ B + B, ∃ d ∈ B + B,
      c + d = (x + x) + (x + y) ∧ s(c, d) ≠ s(x + x, x + y) := by
  obtain ⟨u, hu, v, hv, hsum, huv, hux, hvx⟩ := hB x hx
  suffices h : ∀ z ∈ B, ∀ w ∈ B, z + w = x + x → z ≠ x → z + y ≠ x + x →
      ∃ c ∈ B + B, ∃ d ∈ B + B,
        c + d = (x + x) + (x + y) ∧ s(c, d) ≠ s(x + x, x + y) by
    by_cases huy : u + y = x + x
    · exact h v hv u hu (by rwa [add_comm]) hvx
        (fun hvy ↦ huv (add_right_cancel (huy.trans hvy.symm)))
    · exact h u hu v hv hsum hux huy
  intro z hz w hw hzw hzx hzy
  refine ⟨z + y, Finset.add_mem_add hz hy, w + x, Finset.add_mem_add hw hx, ?_, ?_⟩
  · calc
      z + y + (w + x) = (z + w) + (x + y) := by abel
      _ = _ := by rw [hzw]
  · intro he
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact hzy h
    · exact hzx (add_right_cancel h)

lemma sumset_noUnique {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}
    (hB : ∀ x ∈ B, ∃ u ∈ B, ∃ v ∈ B, u + v = x + x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x) :
    HasNoUniqueRepresentation (B + B) := by
  rw [noUnique_iff_repair]
  intro a ha b hb
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨w, hw, z, hz, rfl⟩ := Finset.mem_add.mp hb
  by_cases h₁ : s(u + w, v + z) = s(u + v, w + z)
  · by_cases h₂ : s(u + z, v + w) = s(u + v, w + z)
    · have h₁' : w = v ∨ u = z := by
        rcases Sym2.eq_iff.mp h₁ with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (add_left_cancel h)
        · exact Or.inr (add_right_cancel (h.trans (add_comm _ _)))
      have h₂' : z = v ∨ u = w := by
        rcases Sym2.eq_iff.mp h₂ with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (add_left_cancel h)
        · right
          exact add_right_cancel h
      rcases h₁' with hwv | huz <;> rcases h₂' with hzv | huw
      · subst w
        subst z
        simpa only [add_comm u v, add_comm (v + v) (v + u), Sym2.eq_swap] using
          three_equal_repair hB hv hu
      · subst w
        subst u
        exact three_equal_repair hB hv hz
      · subst u
        subst z
        simpa only [add_comm w v] using three_equal_repair hB hv hw
      · subst z
        subst w
        simpa only [add_comm (u + u) (u + v), Sym2.eq_swap] using
          three_equal_repair hB hu hv
    · exact ⟨u + z, Finset.add_mem_add hu hz, v + w, Finset.add_mem_add hv hw, by abel, h₂⟩
  · exact ⟨u + w, Finset.add_mem_add hu hw, v + z, Finset.add_mem_add hv hz, by abel, h₁⟩

def cutoff (p : ℕ) : ℕ := (2 * p.log2 + 3) ^ 2

def binaryPrefix (p j : ℕ) : ZMod p := (p / 2^j : ℕ)

def positivePrefixes (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 p.log2).image (binaryPrefix p)

def binarySeed (p : ℕ) : Finset (ZMod p) :=
  {0, 1, -1} ∪ (positivePrefixes p ∪ -positivePrefixes p)

lemma nat_prefix_pos_lt {p j : ℕ} (hp : p > 2) (hj : 1 ≤ j) (hj' : j ≤ p.log2) :
    0 < p / 2^j ∧ p / 2^j < p - 1 := by
  have hpow : 2^j ≤ p := (Nat.le_log2 (by omega)).mp hj'
  have htwo : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hle : p / 2^j ≤ p / 2 := Nat.div_le_div_left htwo (by decide)
  exact ⟨Nat.div_pos hpow (by positivity), by omega⟩

lemma cast_ne_of_lt {p a b : ℕ} (hab : a < b) (hbp : b < p) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hab.trans hbp), Nat.mod_eq_of_lt hbp] at h
  exact hab.ne h

lemma neg_one_eq_cast_pred {p : ℕ} (hp : 0 < p) : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
  have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    calc
      _ = ((p - 1 + 1 : ℕ) : ZMod p) := by rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := by rw [show p - 1 + 1 = p by omega, ZMod.natCast_self]
  exact (eq_neg_of_add_eq_zero_left h).symm

lemma binarySeed_card (p : ℕ) : (binarySeed p).card ≤ 2 * p.log2 + 3 := by
  have hpos : (positivePrefixes p).card ≤ p.log2 := by
    unfold positivePrefixes
    exact Finset.card_image_le.trans (by simp)
  have hbase : ({0, 1, -1} : Finset (ZMod p)).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hs := Finset.card_union_le ({0, 1, -1} : Finset (ZMod p))
    (positivePrefixes p ∪ -positivePrefixes p)
  have ht := Finset.card_union_le (positivePrefixes p) (-positivePrefixes p)
  rw [Finset.card_neg] at ht
  unfold binarySeed
  omega

lemma binarySeed_mem_prefix {p j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ p.log2) :
    binaryPrefix p j ∈ binarySeed p :=
  Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj, hj'⟩)))

lemma binarySeed_mem_zero (p : ℕ) : 0 ∈ binarySeed p := by simp [binarySeed]
lemma binarySeed_mem_one (p : ℕ) : 1 ∈ binarySeed p := by simp [binarySeed]
lemma binarySeed_mem_neg_one (p : ℕ) : -1 ∈ binarySeed p := by simp [binarySeed]

lemma binarySeed_neg_mem {p : ℕ} {a : ZMod p} (ha : a ∈ binarySeed p) :
    -a ∈ binarySeed p := by
  simp only [binarySeed, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_neg'] at ha ⊢
  rcases ha with (rfl | rfl | rfl) | ha | ha
  · simp
  · simp
  · simp
  · exact Or.inr (Or.inr (by simpa))
  · exact Or.inr (Or.inl ha)

lemma exists_small_noUnique {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ A.card ≤ cutoff p ∧ HasNoUniqueRepresentation A := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h1 : 1 ≤ p.log2 := (Nat.le_log2 hp.ne_zero).mpr (by simpa using hp.two_le)
  have hneg : (1 : ZMod p) ≠ -1 := by
    rw [neg_one_eq_cast_pred hp.pos]
    exact_mod_cast cast_ne_of_lt (p := p) (a := 1) (b := p-1) (by omega) (by omega)
  let Repair (x : ZMod p) : Prop :=
    ∃ u ∈ binarySeed p, ∃ v ∈ binarySeed p, u + v = x + x ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x
  have hzero : Repair 0 :=
    ⟨1, binarySeed_mem_one p, -1, binarySeed_mem_neg_one p, by simp, hneg, one_ne_zero, by simp⟩
  have hnegate {x : ZMod p} (hx : Repair x) : Repair (-x) := by
    obtain ⟨u, hu, v, hv, he, huv, hux, hvx⟩ := hx
    exact ⟨-u, binarySeed_neg_mem hu, -v, binarySeed_neg_mem hv,
      by rw [← neg_add, he, neg_add], by simpa using huv, by simpa using hux, by simpa using hvx⟩
  have hprefix (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ p.log2) : Repair (binaryPrefix p j) := by
    let m := p / 2^j
    let q := p / 2^(j-1)
    let r := q % 2
    have hm := nat_prefix_pos_lt hp2 hj hj'
    change 0 < m ∧ m < p - 1 at hm
    have hq : q / 2 = m := by
      dsimp [q, m]
      rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hj]
    have hsplit : q = m + m + r := by
      have he := Nat.mod_add_div q 2
      change r + 2 * (q / 2) = q at he
      omega
    have he : (q : ZMod p) + -(r : ZMod p) = binaryPrefix p j + binaryPrefix p j := by
      have hcast := congrArg (fun t : ℕ ↦ (t : ZMod p)) hsplit
      push_cast at hcast
      change (q : ZMod p) + -(r : ZMod p) = (m : ZMod p) + (m : ZMod p)
      rw [hcast, add_neg_cancel_right]
    have hr : r = 0 ∨ r = 1 := by
      have h := Nat.mod_lt q (by decide : 0 < 2)
      change r < 2 at h
      omega
    have h0m : (0 : ZMod p) ≠ binaryPrefix p j := by
      simpa [m, binaryPrefix] using cast_ne_of_lt (p := p) hm.1 (by omega)
    have hnm : (-1 : ZMod p) ≠ binaryPrefix p j := by
      rw [neg_one_eq_cast_pred hp.pos]
      exact (cast_ne_of_lt hm.2 (by omega)).symm
    have hrmem : -(r : ZMod p) ∈ binarySeed p := by
      rcases hr with h | h <;> simp [h, binarySeed_mem_zero, binarySeed_mem_neg_one]
    have hrm : -(r : ZMod p) ≠ binaryPrefix p j := by
      rcases hr with h | h
      · simpa [h] using h0m
      · simpa [h] using hnm
    by_cases hj1 : j = 1
    · have hqp : q = p := by simp [q, hj1]
      have hr1 : r = 1 := by
        simpa [r, hqp] using Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      refine ⟨(q : ZMod p), ?_, -(r : ZMod p), hrmem, he, ?_, ?_, hrm⟩
      · simpa [hqp] using binarySeed_mem_zero p
      · simp [hqp, hr1]
      · simpa [hqp] using h0m
    · have hjm : 1 ≤ j - 1 := by omega
      have hjm' : j - 1 ≤ p.log2 := by omega
      have hqbound := nat_prefix_pos_lt hp2 hjm hjm'
      change 0 < q ∧ q < p - 1 at hqbound
      have hmq : m < q := by omega
      refine ⟨(q : ZMod p), binarySeed_mem_prefix hjm hjm', -(r : ZMod p),
        hrmem, he, ?_, (cast_ne_of_lt hmq (by omega)).symm, hrm⟩
      rcases hr with h | h
      · simpa [h] using (cast_ne_of_lt (p := p) hqbound.1 (by omega)).symm
      · simp only [h, Nat.cast_one]
        rw [neg_one_eq_cast_pred hp.pos]
        exact cast_ne_of_lt hqbound.2 (by omega)
  have hlast : binaryPrefix p p.log2 = 1 := by
    have hq : p / 2 ^ p.log2 < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by simpa [pow_succ, Nat.mul_comm] using Nat.lt_log2_self (n := p))
    have hpref := (nat_prefix_pos_lt hp2 h1 le_rfl).1
    have he : p / 2 ^ p.log2 = 1 := by omega
    simp [binaryPrefix, he]
  have hone : Repair 1 := hlast ▸ hprefix _ h1 le_rfl
  have hbal : ∀ x ∈ binarySeed p, Repair x := by
    intro x hx
    simp only [binarySeed, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_neg'] at hx
    rcases hx with (rfl | rfl | rfl) | hx | hx
    · exact hzero
    · exact hone
    · exact hnegate hone
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hprefix j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
      rw [← neg_neg x, ← he]
      exact hnegate (hprefix j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  let A := binarySeed p + binarySeed p
  refine ⟨A, ?_, ?_, sumset_noUnique hbal⟩
  · have h01 : ({0, 1} : Finset (ZMod p)) ⊆ A := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simpa using Finset.add_mem_add (binarySeed_mem_zero p) (binarySeed_mem_zero p)
      · rw [Finset.mem_singleton] at ha
        subst a
        simpa using Finset.add_mem_add (binarySeed_mem_one p) (binarySeed_mem_zero p)
    simpa [Finset.card_pair zero_ne_one] using Finset.card_le_card h01
  · unfold A cutoff
    rw [pow_two]
    exact Finset.card_add_le.trans (Nat.mul_le_mul (binarySeed_card p) (binarySeed_card p))

/- ## Collision equations and their common kernel -/

abbrev PairIndex (n : ℕ) := Sym2 (Fin n)
abbrev CollisionIndex (n : ℕ) := PairIndex n × PairIndex n
abbrev Labels (p n : ℕ) := Fin n → ZMod p
abbrev Row (p n : ℕ) := Module.Dual (ZMod p) (Labels p n)

def pairRow (p : ℕ) {n : ℕ} (s : PairIndex n) : Row p n :=
  Sym2.lift ⟨fun i j ↦ LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) i +
    LinearMap.proj j, fun _ _ ↦ add_comm _ _⟩ s

@[simp] lemma pairRow_apply {p n : ℕ} (i j : Fin n) (x : Labels p n) :
    pairRow p s(i, j) x = x i + x j := rfl

def collisionRow (p : ℕ) {n : ℕ} (c : CollisionIndex n) : Row p n :=
  pairRow p c.1 - pairRow p c.2

def differenceRow (p : ℕ) {n : ℕ} (ij : Fin n × Fin n) : Row p n :=
  LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) ij.1 - LinearMap.proj ij.2

@[simp] lemma collisionRow_apply {p n : ℕ} (s t : PairIndex n) (x : Labels p n) :
    collisionRow p (s, t) x = pairRow p s x - pairRow p t x := rfl

@[simp] lemma differenceRow_apply {p n : ℕ} (ij : Fin n × Fin n) (x : Labels p n) :
    differenceRow p ij x = x ij.1 - x ij.2 := rfl

def rowSpace (p : ℕ) {n : ℕ} (S : Finset (CollisionIndex n)) :
    Submodule (ZMod p) (Row p n) :=
  Submodule.span _ (collisionRow p '' (S : Set (CollisionIndex n)))

def rowSubsets (n : ℕ) : Finset (Finset (CollisionIndex n)) :=
  (Finset.range (n + 1)).biUnion fun k ↦ Finset.univ.powersetCard k

lemma mem_rowSubsets {n : ℕ} {S : Finset (CollisionIndex n)} :
    S ∈ rowSubsets n ↔ S.card ≤ n := by
  simp only [rowSubsets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro hk
    exact ⟨S.card, by omega, rfl⟩

def preservesRank {p n : ℕ} (W : Submodule (ZMod p) (Row p n)) (r : Row p n) : Prop :=
  Module.finrank (ZMod p) ↥(W ⊔ Submodule.span _ {r}) = Module.finrank (ZMod p) W

lemma preservesRank_iff {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Row p n)} {r : Row p n} :
    preservesRank W r ↔ r ∈ W := by
  unfold preservesRank
  constructor
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq
      (le_sup_left : W ≤ W ⊔ Submodule.span (ZMod p) {r}) h.symm
    rw [heq]
    exact (show Submodule.span (ZMod p) {r} ≤ W ⊔ Submodule.span (ZMod p) {r} from
      le_sup_right) (Submodule.subset_span (Set.mem_singleton _))
  · intro hr
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)]

lemma rowSpace_has_small_generators {p n : ℕ} [Fact p.Prime]
    (P : Finset (CollisionIndex n)) :
    ∃ S ∈ rowSubsets n, rowSpace p S = rowSpace p P := by
  classical
  let r : CollisionIndex n → Row p n := collisionRow p
  have h0 : LinearIndepOn (ZMod p) r (∅ : Set (CollisionIndex n)) :=
    linearIndepOn_empty _ _
  obtain ⟨T, hTP, -, hgen, hind⟩ :=
    exists_linearIndepOn_extension h0 (Set.empty_subset (P : Set (CollisionIndex n)))
  let S := T.toFinite.toFinset
  have hS : (S : Set (CollisionIndex n)) = T := Set.Finite.coe_toFinset _
  refine ⟨S, mem_rowSubsets.mpr ?_, ?_⟩
  · have hi : LinearIndepOn (ZMod p) r (S : Set (CollisionIndex n)) := by rwa [hS]
    have h := hi.fintype_card_le_finrank
    simpa [Fintype.card_coe, Subspace.dual_finrank_eq, Module.finrank_fin_fun] using h
  · unfold rowSpace
    change Submodule.span (ZMod p) (r '' (S : Set (CollisionIndex n))) = _
    rw [hS]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hTP)) (Submodule.span_le.mpr hgen)

def differenceIndices (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2

def differenceSpace (p : ℕ) {n : ℕ} (T : Finset (Fin n × Fin n)) :
    Submodule (ZMod p) (Row p n) :=
  Submodule.span _ (differenceRow p '' (T : Set (Fin n × Fin n)))

noncomputable def injectionCount {p n : ℕ} (W : Submodule (ZMod p) (Row p n)) : ℤ :=
  ∑ T ∈ (differenceIndices n).powerset,
    (-1 : ℤ) ^ T.card *
      (p : ℤ) ^ (n - Module.finrank (ZMod p) ↥(W ⊔ differenceSpace p T))

lemma card_coannihilator {p n : ℕ} [Fact p.Prime] (W : Submodule (ZMod p) (Row p n)) :
    Nat.card W.dualCoannihilator = p ^ (n - Module.finrank (ZMod p) W) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h : Module.finrank (ZMod p) W + Module.finrank (ZMod p) W.dualCoannihilator = n :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq W).trans (Module.finrank_fin_fun (ZMod p))
  exact congrArg (fun k : ℕ ↦ p ^ k) (by omega :
    Module.finrank (ZMod p) W.dualCoannihilator = n - Module.finrank (ZMod p) W)

lemma span_diff_zero_iff {p n : ℕ} {T : Finset (Fin n × Fin n)} {x : Labels p n} :
    x ∈ (differenceSpace p T).dualCoannihilator ↔ ∀ ij ∈ T, x ij.1 = x ij.2 := by
  change x ∈ (((differenceSpace p T).dualCoannihilator : Submodule _ _) : Set _) ↔ _
  rw [differenceSpace, Submodule.coe_dualCoannihilator_span]
  change (∀ f ∈ differenceRow p '' (T : Set (Fin n × Fin n)), f x = 0) ↔ _
  simp only [Set.forall_mem_image, differenceRow_apply, sub_eq_zero, Finset.mem_coe]

lemma injectionCount_eq_card {p n : ℕ} [Fact p.Prime] (W : Submodule (ZMod p) (Row p n)) :
    injectionCount W = (Nat.card {x : W.dualCoannihilator // Injective x.val} : ℤ) := by
  classical
  let : Fintype W.dualCoannihilator := Fintype.ofFinite _
  let H (ij : Fin n × Fin n) : Finset W.dualCoannihilator :=
    Finset.univ.filter fun x ↦ x.val ij.1 = x.val ij.2
  have hc (T : Finset (Fin n × Fin n)) :
      ((T.inf H).card : ℤ) = (p : ℤ) ^
        (n - Module.finrank (ZMod p) ↥(W ⊔ differenceSpace p T)) := by
    have hh (x : W.dualCoannihilator) :
        x ∈ T.inf H ↔ x.val ∈ (W ⊔ differenceSpace p T).dualCoannihilator := by
      rw [Submodule.dualCoannihilator_sup_eq, Submodule.mem_inf, span_diff_zero_iff,
        Finset.mem_inf]
      simp [H, x.property]
    have he : ↥(T.inf H) ≃ (W ⊔ differenceSpace p T).dualCoannihilator :=
      { toFun := fun x ↦ ⟨x.val.val, (hh x.val).mp x.property⟩
        invFun := fun x ↦
          let hx := Submodule.dualCoannihilator_anti
            (le_sup_left : W ≤ W ⊔ differenceSpace p T) x.property
          ⟨⟨x.val, hx⟩, (hh _).mpr x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have he' := Nat.card_congr he
    rw [show Nat.card ↥(T.inf H) = (T.inf H).card by simp, card_coannihilator] at he'
    exact_mod_cast he'
  have hgood (x : W.dualCoannihilator) :
      x ∈ (differenceIndices n).inf (fun ij ↦ (H ij)ᶜ) ↔ Injective x.val := by
    rw [Finset.mem_inf]
    simp only [differenceIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      H]
    constructor
    · intro h i j hij
      by_contra hne
      exact h (i, j) hne hij
    · intro h ij hij hmem
      exact hij (h hmem)
  let e : ↥((differenceIndices n).inf (fun ij ↦ (H ij)ᶜ)) ≃
      {x : W.dualCoannihilator // Injective x.val} :=
    Equiv.subtypeEquivRight hgood
  unfold injectionCount
  simp_rw [← hc]
  rw [← Finset.inclusion_exclusion_card_inf_compl]
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact_mod_cast h

lemma not_mem_of_injective {p n : ℕ} {W : Submodule (ZMod p) (Row p n)}
    (x : W.dualCoannihilator) (hx : Injective x.val) {i j : Fin n} (hij : i ≠ j) :
    differenceRow p (i, j) ∉ W := by
  intro hw
  apply hij
  apply hx
  have he := (Submodule.mem_dualCoannihilator _).mp x.property _ hw
  simpa [sub_eq_zero] using he

lemma injective_of_separation {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Row p n)) (hsize : n * n < p)
    (hsep : ∀ i j : Fin n, i ≠ j → differenceRow p (i, j) ∉ W) :
    ∃ x : W.dualCoannihilator, Injective x.val := by
  classical
  let V := W.dualCoannihilator
  let : Fintype V := Fintype.ofFinite _
  let H (ij : Fin n × Fin n) : Finset V :=
    Finset.univ.filter fun x ↦ differenceRow p ij x.val = 0
  have hbound (ij : Fin n × Fin n) (hij : ij ∈ differenceIndices n) :
      p * (H ij).card ≤ Fintype.card V := by
    have hij' : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    let f : V →ₗ[ZMod p] ZMod p := (differenceRow p ij).comp V.subtype
    have hf : f ≠ 0 := by
      intro hf
      apply hsep ij.1 ij.2 hij'
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      have he : f ⟨x, hx⟩ = 0 := by rw [hf]; rfl
      exact he
    have hfker : f.ker < ⊤ := lt_top_iff_ne_top.mpr (by
      rwa [ne_eq, LinearMap.ker_eq_top])
    have hlt := Submodule.finrank_lt_finrank_of_lt hfker
    rw [finrank_top] at hlt
    have hc : (H ij).card = p ^ Module.finrank (ZMod p) f.ker := by
      let e : ↥(H ij) ≃ f.ker := Equiv.subtypeEquivRight (by
        intro v
        rw [LinearMap.mem_ker]
        exact ⟨fun hv ↦ (Finset.mem_filter.mp hv).2,
          fun hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
      have h := Nat.card_congr e
      rwa [show Nat.card ↥(H ij) = (H ij).card by simp,
        Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
    rw [hc, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, ← pow_succ']
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt
  have hle : p * ((differenceIndices n).biUnion H).card ≤
      n * n * Fintype.card V := by
    calc
      _ ≤ p * ∑ ij ∈ differenceIndices n, (H ij).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ ij ∈ differenceIndices n, p * (H ij).card := Finset.mul_sum _ _ _
      _ ≤ (differenceIndices n).card * Fintype.card V := by
        simpa using Finset.sum_le_sum hbound
      _ ≤ _ := Nat.mul_le_mul_right _ (by
        simpa [differenceIndices] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n))
            (fun ij ↦ ij.1 ≠ ij.2))
  have hs : ((differenceIndices n).biUnion H).card < Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    exact Nat.lt_of_mul_lt_mul_left
      (hle.trans_lt (Nat.mul_lt_mul_of_pos_right hsize hpos))
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ((differenceIndices n).biUnion H).card < (Finset.univ : Finset V).card by simpa using hs)
  refine ⟨x, ?_⟩
  intro i j h
  by_contra hne
  refine hx (Finset.mem_biUnion.mpr ⟨(i, j), by simp [differenceIndices, hne], ?_⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mpr h⟩

def admitsInjection {p n : ℕ} (W : Submodule (ZMod p) (Row p n)) : Prop :=
  if n * n < p then
    ∀ i j : Fin n, i ≠ j → ¬ preservesRank W (differenceRow p (i, j))
  else
    0 < injectionCount W

lemma admitsInjection_iff {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Row p n)) :
    admitsInjection W ↔ ∃ x : W.dualCoannihilator, Injective x.val := by
  unfold admitsInjection
  split_ifs with h
  · simp only [preservesRank_iff]
    exact ⟨injective_of_separation W h, fun ⟨x, hx⟩ _ _ hij ↦ not_mem_of_injective x hx hij⟩
  · rw [injectionCount_eq_card]
    let : Fintype {x : W.dualCoannihilator // Injective x.val} := Fintype.ofFinite _
    rw [Int.natCast_pos, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩⟩

/- ## Integer matrices and modular rank -/

/-- The coefficient of a label in the sum of two entries of an unordered pair. -/
def pairCoefficient {n : ℕ} (u : PairIndex n) (j : Fin n) : ℤ :=
  Sym2.lift ⟨fun i k ↦ (if i = j then 1 else 0) + (if k = j then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩ u

def collisionCoefficients {n : ℕ} (c : CollisionIndex n) (j : Fin n) : ℤ :=
  pairCoefficient c.1 j - pairCoefficient c.2 j

def differenceCoefficients {n : ℕ} (d : Fin n × Fin n) (j : Fin n) : ℤ :=
  (if d.1 = j then 1 else 0) - (if d.2 = j then 1 else 0)

noncomputable def rankMod (p : ℕ) {n : ℕ} {I : Type*} (rows : I → Fin n → ℤ) : ℕ :=
  Matrix.rank (fun i j ↦ (rows i j : ZMod p))

def collisionMatrix {n : ℕ} (S : Finset (CollisionIndex n)) (i : S) (j : Fin n) : ℤ :=
  collisionCoefficients i.val j

def differenceMatrix {n : ℕ} (T : Finset (Fin n × Fin n)) (i : T) (j : Fin n) : ℤ :=
  differenceCoefficients i.val j

def keepsRank (p : ℕ) {n : ℕ} (S : Finset (CollisionIndex n)) (r : Fin n → ℤ) : Prop :=
  rankMod p (Sum.elim (collisionMatrix S) (fun _ : Unit ↦ r)) = rankMod p (collisionMatrix S)

noncomputable def matrixInjectionCount (p : ℕ) {n : ℕ} (S : Finset (CollisionIndex n)) : ℤ :=
  ∑ T ∈ (differenceIndices n).powerset,
    (-1 : ℤ) ^ T.card *
      (p : ℤ) ^ (n - rankMod p (Sum.elim (collisionMatrix S) (differenceMatrix T)))

def passesMatrixTests (p : ℕ) {n : ℕ} (S : Finset (CollisionIndex n)) : Prop :=
  (if n * n < p then
      ∀ i j : Fin n, i ≠ j → ¬ keepsRank p S (differenceCoefficients (i, j))
    else
      0 < matrixInjectionCount p S) ∧
  ∀ s : PairIndex n, ∃ t : PairIndex n, t ≠ s ∧ keepsRank p S (collisionCoefficients (s, t))

lemma pairCoefficient_cast {p n : ℕ} (u : PairIndex n) (j : Fin n) :
    (pairCoefficient u j : ZMod p) = pairRow p u (Pi.single j 1) := by
  induction u using Sym2.ind with
  | _ i k =>
    simp only [pairCoefficient, Sym2.lift_mk, pairRow_apply, Pi.single_apply]
    by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk, one_add_one_eq_two]

lemma collisionCoefficients_cast {p n : ℕ} (c : CollisionIndex n) (j : Fin n) :
    (collisionCoefficients c j : ZMod p) = collisionRow p c (Pi.single j 1) := by
  rcases c with ⟨u, v⟩
  simp [collisionCoefficients, pairCoefficient_cast]

lemma differenceCoefficients_cast {p n : ℕ} (d : Fin n × Fin n) (j : Fin n) :
    (differenceCoefficients d j : ZMod p) = differenceRow p d (Pi.single j 1) := by
  simp only [differenceCoefficients, differenceRow_apply, Pi.single_apply]
  by_cases hi : d.1 = j <;> by_cases hk : d.2 = j <;> simp [hi, hk]

lemma rankMod_eq_finrank {p n : ℕ} [Fact p.Prime] {I : Type*} [Finite I]
    (rows : I → Fin n → ℤ) (functions : I → Row p n)
    (h : ∀ i j, (rows i j : ZMod p) = functions i (Pi.single j 1)) :
    rankMod p rows = Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) (Set.range functions)) := by
  classical
  let M : Matrix I (Fin n) (ZMod p) := fun i j ↦ (rows i j : ZMod p)
  let b := Pi.basisFun (ZMod p) (Fin n)
  let e := b.dualBasis.equivFun
  have hm : M.row = e ∘ functions := by
    funext i j
    change (rows i j : ZMod p) = e (functions i) j
    rw [Module.Basis.dualBasis_equivFun, Pi.basisFun_apply]
    exact h i j
  change M.rank = _
  rw [M.rank_eq_finrank_span_row, hm, Set.range_comp]
  have he : Submodule.span (ZMod p) (e '' Set.range functions) =
      (Submodule.span (ZMod p) (Set.range functions)).map e.toLinearMap :=
    (Submodule.map_span _ _).symm
  rw [he, e.finrank_map_eq]

lemma span_range_sum {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {I J : Type*} (r : I → U) (s : J → U) :
    Submodule.span F (Set.range (Sum.elim r s)) =
      Submodule.span F (Set.range r) ⊔ Submodule.span F (Set.range s) := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i|j, rfl⟩
    · exact Or.inl (Set.mem_range_self i)
    · exact Or.inr (Set.mem_range_self j)
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

lemma range_finset {I U : Type*} (f : I → U) (S : Finset I) :
    Set.range (fun i : S ↦ f i.val) = f '' (S : Set I) := by
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

lemma rankMod_collisionMatrix {p n : ℕ} [Fact p.Prime] (S : Finset (CollisionIndex n)) :
    rankMod p (collisionMatrix S) = Module.finrank (ZMod p) (rowSpace p S) := by
  rw [rankMod_eq_finrank (collisionMatrix S)
    (fun i ↦ collisionRow p i.val) (fun i ↦ collisionCoefficients_cast i.val)]
  rw [range_finset, rowSpace]

lemma rankMod_augment {p n : ℕ} [Fact p.Prime] {I : Type*} [Finite I]
    (S : Finset (CollisionIndex n)) (v : I → Fin n → ℤ) (r : I → Row p n)
    (h : ∀ i j, (v i j : ZMod p) = r i (Pi.single j 1)) :
    rankMod p (Sum.elim (collisionMatrix S) v) =
      Module.finrank (ZMod p) ↥(rowSpace p S ⊔ Submodule.span _ (Set.range r)) := by
  rw [rankMod_eq_finrank _ (Sum.elim (fun i : S ↦ collisionRow p i.val) r) ?_,
    span_range_sum]
  · rw [range_finset, rowSpace]
  · rintro (i|i) j
    · exact collisionCoefficients_cast i.val j
    · exact h i j

lemma keepsRank_iff {p n : ℕ} [Fact p.Prime] (S : Finset (CollisionIndex n))
    (v : Fin n → ℤ) (r : Row p n) (h : ∀ j, (v j : ZMod p) = r (Pi.single j 1)) :
    keepsRank p S v ↔ preservesRank (rowSpace p S) r := by
  unfold keepsRank preservesRank
  rw [rankMod_collisionMatrix, rankMod_augment _ _ (fun _ : Unit ↦ r) (fun _ ↦ h)]
  rw [Set.range_const]

lemma matrixInjectionCount_eq {p n : ℕ} [Fact p.Prime] (S : Finset (CollisionIndex n)) :
    matrixInjectionCount p S = injectionCount (rowSpace p S) := by
  unfold matrixInjectionCount injectionCount
  apply Finset.sum_congr rfl
  intro T _
  rw [rankMod_augment S (differenceMatrix T) (fun i ↦ differenceRow p i.val)
    (fun i ↦ differenceCoefficients_cast i.val)]
  rw [range_finset, differenceSpace]

lemma passesMatrixTests_iff {p n : ℕ} [Fact p.Prime] (S : Finset (CollisionIndex n)) :
    passesMatrixTests p S ↔ admitsInjection (rowSpace p S) ∧
      ∀ s : PairIndex n, ∃ t : PairIndex n, t ≠ s ∧
        preservesRank (rowSpace p S) (collisionRow p (s, t)) := by
  unfold passesMatrixTests admitsInjection
  simp_rw [keepsRank_iff _ _ _ (differenceCoefficients_cast _),
    keepsRank_iff _ _ _ (collisionCoefficients_cast _), matrixInjectionCount_eq]

/- ## Recovering the minimum -/

noncomputable def noCertificate (p n : ℕ) : ℕ := by
  classical
  exact ∏ S ∈ rowSubsets n, if passesMatrixTests p S then 0 else 1

lemma repairLabels_iff {p n : ℕ} (x : Labels p n) (hx : Injective x) :
    (∀ s : PairIndex n, ∃ t : PairIndex n, t ≠ s ∧ pairRow p s x = pairRow p t x) ↔
      HasNoUniqueRepresentation (Finset.univ.image x) := by
  rw [noUnique_iff_repair]
  constructor
  · intro h a ha b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, hs⟩ := h s(i, j)
    induction t using Sym2.ind with
    | _ k l =>
      exact ⟨x k, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        x l, Finset.mem_image_of_mem _ (Finset.mem_univ _), hs.symm,
        fun h ↦ ht (Sym2.eq_iff.mpr ((Sym2.eq_iff.mp h).imp
          (fun ⟨h₁, h₂⟩ ↦ ⟨hx h₁, hx h₂⟩) (fun ⟨h₁, h₂⟩ ↦ ⟨hx h₁, hx h₂⟩)))⟩
  · intro h s
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨a, ha, b, hb, hs, hne⟩ := h (x i)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (x j)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨s(k, l), fun he ↦ hne (congrArg (Sym2.map x) he), hs.symm⟩

lemma exists_certificate_iff {p n : ℕ} [Fact p.Prime] :
    (∃ S ∈ rowSubsets n, passesMatrixTests p S) ↔
      ∃ A : Finset (ZMod p), A.card = n ∧ HasNoUniqueRepresentation A := by
  classical
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨hinj, hrows⟩ := (passesMatrixTests_iff S).mp hS
    obtain ⟨x, hx⟩ := (admitsInjection_iff _).mp hinj
    refine ⟨Finset.univ.image x.val, ?_, (repairLabels_iff _ hx).mp ?_⟩
    · rw [Finset.card_image_of_injective _ hx]
      simp
    · intro s
      obtain ⟨t, hne, ht⟩ := hrows s
      have hrow := (Submodule.mem_dualCoannihilator _).mp x.property _
        (preservesRank_iff.mp ht)
      exact ⟨t, hne, sub_eq_zero.mp hrow⟩
  · rintro ⟨A, hn, hA⟩
    let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hn)).symm
    let x : Labels p n := fun i ↦ (e i).val
    have hx : Injective x := Subtype.val_injective.comp e.injective
    have hA' : Finset.univ.image x = A := by
      ext a
      constructor
      · rintro ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact (e i).property
      · intro ha
        exact Finset.mem_image.mpr ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, by simp [x]⟩
    have hr := (repairLabels_iff x hx).mpr (hA'.symm ▸ hA)
    let P : Finset (CollisionIndex n) := Finset.univ.filter fun c ↦ collisionRow p c x = 0
    obtain ⟨S, hS, he⟩ := rowSpace_has_small_generators (p := p) P
    refine ⟨S, hS, (passesMatrixTests_iff S).mpr ⟨(admitsInjection_iff _).mpr ?_, ?_⟩⟩
    · have hx' : x ∈ (rowSpace p S).dualCoannihilator := by
        rw [he]
        change x ∈ ((rowSpace p P).dualCoannihilator : Set (Labels p n))
        rw [rowSpace, Submodule.coe_dualCoannihilator_span]
        rintro r ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp hc).2
      exact ⟨⟨x, hx'⟩, hx⟩
    · intro s
      obtain ⟨t, hne, hst⟩ := hr s
      refine ⟨t, hne, preservesRank_iff.mpr ?_⟩
      rw [he]
      apply Submodule.subset_span
      refine ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa using sub_eq_zero.mpr hst

lemma noCertificate_eq_zero {p n : ℕ} [Fact p.Prime]
    (h : ∃ A : Finset (ZMod p), A.card = n ∧ HasNoUniqueRepresentation A) :
    noCertificate p n = 0 := by
  classical
  obtain ⟨S, hS, hT⟩ := exists_certificate_iff.mpr h
  unfold noCertificate
  exact Finset.prod_eq_zero hS (if_pos hT)

lemma noCertificate_eq_one {p n : ℕ} [Fact p.Prime]
    (h : ¬ ∃ A : Finset (ZMod p), A.card = n ∧ HasNoUniqueRepresentation A) :
    noCertificate p n = 1 := by
  classical
  unfold noCertificate
  apply Finset.prod_eq_one
  intro S hS
  exact if_neg (fun hT ↦ h (exists_certificate_iff.mp ⟨S, hS, hT⟩))

noncomputable def exactSize (p : ℕ) : ℕ :=
  2 + ∑ t ∈ Finset.Ico 2 (cutoff p),
    ∏ n ∈ Finset.Icc 2 t, noCertificate p n

lemma exactSize_eq_m {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (exactSize p : ℝ) = Green27.m p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P (n : ℕ) := 2 ≤ n ∧
    ∃ A : Finset (ZMod p), A.card = n ∧ HasNoUniqueRepresentation A
  obtain ⟨A, hA2, hAbound, hA⟩ := exists_small_noUnique hp hp2
  have hP : ∃ n, P n := ⟨A.card, hA2, A, rfl, hA⟩
  let d := Nat.find hP
  have hd : P d := Nat.find_spec hP
  have hd2 : 2 ≤ d := hd.1
  have hdbound : d ≤ cutoff p := (Nat.find_min' hP ⟨hA2, A, rfl, hA⟩).trans hAbound
  have hf (t : ℕ) : (∏ n ∈ Finset.Icc 2 t, noCertificate p n) = if t < d then 1 else 0 := by
    by_cases ht : t < d
    · rw [if_pos ht]
      apply Finset.prod_eq_one
      intro n hn
      obtain ⟨hn2, hnt⟩ := Finset.mem_Icc.mp hn
      exact noCertificate_eq_one (fun h ↦ Nat.find_min hP (hnt.trans_lt ht) ⟨hn2, h⟩)
    · rw [if_neg ht]
      exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hd2, Nat.le_of_not_gt ht⟩)
        (noCertificate_eq_zero hd.2)
  have hfilter :
      (Finset.Ico 2 (cutoff p)).filter (· < d) = Finset.Ico 2 d := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hsize : exactSize p = d := by
    unfold exactSize
    simp_rw [hf]
    rw [← Finset.sum_filter, hfilter]
    simp
    omega
  rw [hsize]
  symm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨B, hB, hb⟩ := hd.2
    exact ⟨B, hB ▸ hd2, hb, by rw [hB]⟩
  · rintro x ⟨B, hB2, hB, rfl⟩
    exact_mod_cast Nat.find_min' hP ⟨hB2, B, rfl, hB⟩

end Green27Formula

open Filter Asymptotics

noncomputable def OMA.answer : ℕ → ℝ :=
  fun p ↦ (Green27Formula.exactSize p : ℝ)

theorem OMA.solution : Green27.green_27.equivalent.answer = OMA.answer →
    type_of% @Green27.green_27.equivalent := by
  intro h
  rw [h]
  apply Filter.EventuallyEq.isEquivalent
  have hp : ∀ᶠ p in Green27.primesAtTop, p.Prime := by
    apply Filter.mem_inf_of_right
    exact Filter.mem_principal_self _
  have hlarge : ∀ᶠ p : ℕ in Green27.primesAtTop, 2 < p :=
    Filter.mem_inf_of_left (Filter.eventually_gt_atTop 2)
  filter_upwards [hp, hlarge] with p hprime htwo
  exact Green27Formula.exactSize_eq_m hprime htwo
