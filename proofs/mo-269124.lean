import OMAStatements.S_mo_269124

/-!
The product of alternating groups of degrees `4 * 2 ^ (2 ^ (n + 1))` has automatic
continuity into second-countable Hausdorff groups. Binary prefixes encode commutators
that detect the first differing bit. This forces the images of the tail flips to
converge to the identity. Each group element is a product of eight conjugates of the
full flip, so its tails have the same convergence, and Baire category gives continuity.
-/

open Filter Set Topology
open Equiv Equiv.Perm

namespace OMA.Mo269124

noncomputable section

private abbrev Prefix (n : ℕ) := Fin (n + 1) → Bool
private abbrev Vector (n : ℕ) := Prefix n → Bool
private abbrev Points (n : ℕ) := (Vector n × Bool) × Bool
private abbrev Factor (n : ℕ) := alternatingGroup (Points n)
private abbrev K := (n : ℕ) → Factor n

scoped instance (n : ℕ) : TopologicalSpace (Factor n) := ⊥
scoped instance (n : ℕ) : DiscreteTopology (Factor n) := ⟨rfl⟩

private def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

private def tail {G : ℕ → Type*} [∀ n, One (G n)] (x : ∀ n, G n) (k : ℕ) :
    ∀ n, G n := fun n => if k ≤ n then x n else 1

private def doublePerm {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    alternatingGroup (α × Bool) :=
  ⟨prodCongrLeft (fun _ : Bool => p), by
    rw [mem_alternatingGroup, sign_prodCongrLeft, Fintype.prod_bool]
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]⟩

private def toggle {n : ℕ} (p : Prefix n) (x : Vector n) : Vector n :=
  Function.update x p (!(x p))

private theorem toggle_involutive {n : ℕ} (p : Prefix n) :
    Function.Involutive (toggle p) := by
  intro x
  funext q
  by_cases h : q = p <;> simp [toggle, h, Function.update_of_ne]

private def involutionPerm {α : Type*} (f : α → α) (hf : Function.Involutive f) : Perm α :=
  ⟨f, f, hf, hf⟩

private def aPerm {n : ℕ} (p : Prefix n) : Perm (Vector n × Bool) :=
  (involutionPerm _ (toggle_involutive p)).prodCongr (Equiv.refl Bool)

private def bPerm {n : ℕ} (p : Prefix n) : Perm (Vector n × Bool) :=
  involutionPerm (fun (x, z) => (x, z ^^ x p)) (by
    rintro ⟨x, z⟩
    cases z <;> cases h : x p <;> simp [h])

private def cPerm (n : ℕ) : Perm (Vector n × Bool) :=
  (Equiv.refl (Vector n)).prodCongr (involutionPerm _ Bool.not_not)

private def flip (n : ℕ) : Factor n := doublePerm (cPerm n)

private theorem comm_ab {n : ℕ} (p q : Prefix n) :
    comm (doublePerm (aPerm p)) (doublePerm (bPerm q)) =
      if p = q then flip n else 1 := by
  classical
  by_cases he : p = q
  · subst q
    simp only [if_true]
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨⟨x, z⟩, w⟩
    change ((toggle p (toggle p x), (z ^^ x p) ^^ toggle p x p), w) = ((x, !z), w)
    rw [toggle_involutive]
    change ((x, (z ^^ x p) ^^ Function.update x p (!(x p)) p), w) = _
    rw [Function.update_self]
    cases z <;> cases h : x p <;> rfl
  · simp only [if_neg he]
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨⟨x, z⟩, w⟩
    change ((toggle p (toggle p x), (z ^^ x q) ^^ toggle p x q), w) = ((x, z), w)
    rw [toggle_involutive]
    change ((x, (z ^^ x q) ^^ Function.update x p (!(x p)) q), w) = _
    rw [Function.update_of_ne (Ne.symm he)]
    cases z <;> cases h : x q <;> rfl

private theorem flip_square (n : ℕ) : ((flip n : Factor n) : Perm (Points n)) ^ 2 = 1 := by
  rw [pow_two]
  apply Equiv.ext
  rintro ⟨⟨x, z⟩, w⟩
  change ((x, !(!z)), w) = ((x, z), w)
  rw [Bool.not_not]

private theorem flip_ne_fixed (n : ℕ) (x : Points n) :
    (flip n : Perm (Points n)) x ≠ x := by
  rcases x with ⟨⟨v, z⟩, w⟩
  change ((v, !z), w) ≠ ((v, z), w)
  cases z <;> simp

private def initialBits (s : ℕ → Bool) (n : ℕ) : Prefix n := fun i => s i

private def aSeq (s : ℕ → Bool) : K := fun n => doublePerm (aPerm (initialBits s n))
private def bSeq (s : ℕ → Bool) : K := fun n => doublePerm (bPerm (initialBits s n))

private theorem prefix_eq_iff (s t : ℕ → Bool) (n : ℕ) :
    initialBits s n = initialBits t n ↔ ∀ j ≤ n, s j = t j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j, by omega⟩
  · intro h
    funext j
    exact h j (by have := j.isLt; omega)

private theorem comm_tail {s t : ℕ → Bool} {k : ℕ} (hk : s k ≠ t k)
    (hprev : ∀ j < k, s j = t j) :
    comm (aSeq s) (bSeq s) * (comm (aSeq s) (bSeq t))⁻¹ = tail flip k := by
  funext n
  change comm (doublePerm (aPerm (initialBits s n))) (doublePerm (bPerm (initialBits s n))) *
    (comm (doublePerm (aPerm (initialBits s n))) (doublePerm (bPerm (initialBits t n))))⁻¹ = _
  rw [comm_ab, comm_ab]
  simp only [tail]
  by_cases h : k ≤ n
  · have hne : initialBits s n ≠ initialBits t n := fun he => hk ((prefix_eq_iff s t n).1 he k h)
    simp [hne, h]
  · have he : initialBits s n = initialBits t n := (prefix_eq_iff s t n).2 fun j hj =>
      hprev j (by omega)
    simp [he, h]

/-- A continuous relation containing the diagonal relates two distinct indices of
any uncountable family in a second-countable space. -/
private theorem close_pair {I X Y : Type*} [Uncountable I] [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] (f : I → X) (r : X × X → Y)
    (hr : Continuous r) {U : Set Y} (hU : ∀ x : X, U ∈ 𝓝 (r (x, x))) :
    ∃ i j, i ≠ j ∧ r (f i, f j) ∈ U := by
  classical
  have hbox (x : X) : ∃ W ∈ 𝓝 x, W ×ˢ W ⊆ r ⁻¹' U := by
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      mem_nhds_prod_iff.1 (hr.continuousAt.preimage_mem_nhds (hU x))
    exact ⟨A ∩ B, inter_mem hA hB, fun _ hy => hAB ⟨hy.1.1, hy.2.2⟩⟩
  choose W hW hWW using hbox
  obtain ⟨C, hC, hcover⟩ := TopologicalSpace.countable_cover_nhds hW
  have hindex (i : I) : ∃ c : C, f i ∈ W c := by
    have hc : f i ∈ ⋃ c ∈ C, W c := by rw [hcover]; trivial
    simpa only [mem_iUnion, Subtype.exists] using hc
  choose c hc using hindex
  let _ : Countable C := hC.to_subtype
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp
    (not_injective_uncountable_countable c)
  exact ⟨i, j, hne, hWW (c i) ⟨hc i, hij ▸ hc j⟩⟩

private theorem uncountable_bits {S : Set ℕ} (hS : S.Infinite) : Uncountable (S → Bool) := by
  rw [← not_countable_iff]
  intro hc
  let e := hS.natEmbedding S
  obtain ⟨b, hb⟩ := exists_surjective_nat (S → Bool)
  obtain ⟨i, hi⟩ := hb (fun x => !(b (Function.invFun e x) x))
  have hi' := congrFun hi (e i)
  change b i (e i) = !(b (Function.invFun e (e i)) (e i)) at hi'
  rw [Function.leftInverse_invFun e.injective i] at hi'
  cases hbit : b i (e i) <;> simp [hbit] at hi'

private def fillBits {S : Set ℕ} (b : S → Bool) (n : ℕ) : Bool := by
  classical
  exact if hn : n ∈ S then b ⟨n, hn⟩ else false

private theorem fillBits_injective {S : Set ℕ} : Function.Injective (@fillBits S) := by
  intro b c h
  funext i
  simpa [fillBits, i.property] using congrFun h i.val

/-- The images of the tail flips tend to the identity for every homomorphism
into a second-countable topological group. -/
private theorem tendsto_flip {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [SecondCountableTopology P] (h : K →* P) :
    Tendsto (fun k => h (tail flip k)) atTop (𝓝 1) := by
  classical
  intro U hU
  change ∀ᶠ k in atTop, h (tail flip k) ∈ U
  by_contra hbad
  let S : Set ℕ := {k | h (tail flip k) ∉ U}
  have hS : S.Infinite := Nat.frequently_atTop_iff_infinite.1 (by simpa [Filter.Frequently] using hbad)
  let _ : Uncountable (S → Bool) := uncountable_bits hS
  let f (s : S → Bool) : P × P := (h (aSeq (fillBits s)), h (bSeq (fillBits s)))
  let r (xy : (P × P) × (P × P)) : P :=
    comm xy.1.1 xy.1.2 * (comm xy.1.1 xy.2.2)⁻¹
  have hr : Continuous r := by
    dsimp [r, comm]
    fun_prop
  have hd (x : P × P) : U ∈ 𝓝 (r (x, x)) := by simpa [r] using hU
  obtain ⟨s, t, hne, hst⟩ := close_pair f r hr hd
  have hdiff : ∃ i, fillBits s i ≠ fillBits t i := by
    by_contra! hEq
    exact hne (fillBits_injective (funext hEq))
  let k := Nat.find hdiff
  have hk : fillBits s k ≠ fillBits t k := Nat.find_spec hdiff
  have hprev (i : ℕ) (hi : i < k) : fillBits s i = fillBits t i :=
    not_ne_iff.mp (Nat.find_min hdiff hi)
  have hkS : k ∈ S := by
    by_contra hn
    exact hk (by simp [fillBits, hn])
  apply hkS
  simpa only [r, f, comm, map_mul, map_inv, ← comm_tail hk hprev] using hst

private def head (k : ℕ) (x : K) : K := fun n => if n < k then x n else 1

private theorem head_mul (k : ℕ) (x y : K) : head k (x * y) = head k x * head k y := by
  funext n
  by_cases hn : n < k <;> simp [head, hn]

private theorem head_tail (k : ℕ) (x : K) : head k x * tail x k = x := by
  funext n
  by_cases hn : k ≤ n <;> simp [head, tail, hn, not_lt_of_ge, Nat.lt_of_not_ge]

private def restrictHead (k : ℕ) (x : K) (n : Fin k) : Factor n := x n

private theorem continuous_restrictHead (k : ℕ) : Continuous (restrictHead k) :=
  continuous_pi fun n => continuous_apply (n : ℕ)

private theorem continuous_head_apply {P : Type*} [TopologicalSpace P] (h : K → P) (k : ℕ) :
    Continuous (fun x => h (head k x)) := by
  let extendHead (z : ∀ n : Fin k, Factor n) : K :=
    fun n => if hn : n < k then z ⟨n, hn⟩ else 1
  exact (continuous_of_discreteTopology (f := h ∘ extendHead)).comp (continuous_restrictHead k)

open scoped Pointwise in
/-- Pointwise convergence along tails implies continuity by Baire category. -/
private theorem continuous_of_tails {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] (h : K →* P)
    (ht : ∀ x : K, Tendsto (fun n => h (tail x n)) atTop (𝓝 1)) : Continuous h := by
  classical
  have hp (x : K) : Tendsto (fun n => h (head n x)) atTop (𝓝 (h x)) := by
    have he (n : ℕ) : h (head n x) = h x * (h (tail x n))⁻¹ := by
      apply eq_mul_inv_iff_mul_eq.2
      rw [← map_mul, head_tail]
    simp only [he]
    simpa using (ht x).inv.const_mul (h x)
  apply continuous_of_tendsto_nhds_one h
  intro U hU
  obtain ⟨C, hC, hCc, hCs, hCU⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨D, hD, -, hDs, hDC⟩ := exists_closed_nhds_one_inv_eq_mul_subset hC
  let A (N : ℕ) := ⋂ m : ℕ, ⋂ (_ : N ≤ m),
    (fun x => (h (head N x))⁻¹ * h (head m x)) ⁻¹' C
  have hAc (N : ℕ) : IsClosed (A N) := by
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      hCc.preimage ((continuous_head_apply h N).inv.mul (continuous_head_apply h m))
  have hAcover : ⋃ N, A N = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hpoint : Tendsto (fun m => (h x)⁻¹ * h (head m x)) atTop (𝓝 1) := by
      simpa using (hp x).const_mul ((h x)⁻¹)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hpoint.eventually_mem hD)
    refine mem_iUnion.2 ⟨N, mem_iInter.2 fun m => mem_iInter.2 fun hm => ?_⟩
    have hd₁ : ((h x)⁻¹ * h (head N x))⁻¹ ∈ D := by
      rw [← hDs]
      exact Set.inv_mem_inv.2 (hN N le_rfl)
    have hd₂ := hN m hm
    have hmem := hDC (Set.mul_mem_mul hd₁ hd₂)
    simpa using hmem
  obtain ⟨N, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hAc hAcover
  have hlimit (x : K) (hx : x ∈ A N) : (h (head N x))⁻¹ * h x ∈ C := by
    apply hCc.mem_of_tendsto ((hp x).const_mul ((h (head N x))⁻¹))
    exact eventually_atTop.2 ⟨N, fun m hm => mem_iInter.1 (mem_iInter.1 hx m) hm⟩
  have hy' := hlimit y (interior_subset hy)
  have hyinv : ((h (head N y))⁻¹ * h y)⁻¹ ∈ C := by
    rw [← hCs]
    exact Set.inv_mem_inv.2 hy'
  have hynear : ∀ᶠ x : K in 𝓝 1, y * x ∈ interior (A N) := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using (isOpen_interior.mem_nhds hy)
  have hhead : ∀ᶠ x : K in 𝓝 1, restrictHead N x = 1 := by
    have hs : ({1} : Set (∀ n : Fin N, Factor n)) ∈ 𝓝 (restrictHead N (1 : K)) :=
      (isOpen_discrete _).mem_nhds rfl
    exact (continuous_restrictHead N).continuousAt.preimage_mem_nhds hs
  change ∀ᶠ x : K in 𝓝 1, h x ∈ U
  filter_upwards [hynear, hhead] with x hx hx'
  have htrunc : head N x = 1 := by
    funext n
    by_cases hn : n < N
    · simpa [head, hn, restrictHead] using congrFun hx' ⟨n, hn⟩
    · simp [head, hn]
  have hmem := hCU (Set.mul_mem_mul hyinv (hlimit (y * x) (interior_subset hx)))
  simpa [head_mul, htrunc, map_mul, mul_assoc] using hmem

/-- A cyclic rotation is the product of two reflections. Applying this on disjoint
cycle supports expresses an arbitrary permutation as a product of two involutions. -/
private theorem two_involutions {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    ∃ a b : Perm α, a * b = σ ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧
      a.support ⊆ σ.support ∧ b.support ⊆ σ.support := by
  classical
  induction σ using cycle_induction_on with
  | base_one =>
    exact ⟨1, 1, by simp, by simp, by simp, le_rfl, le_rfl⟩
  | base_cycles σ hσ =>
    let m := σ.support.card
    have hm : 2 ≤ m := two_le_card_support_of_ne_one hσ.ne_one
    let e : Fin m ≃ {x // x ∈ σ.support} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact (Fintype.card_coe _).symm)
    let r := (finRotate m).extendDomain e
    have hr : r.IsCycle := (isCycle_finRotate_of_le hm).extendDomain e
    have hcard : r.support.card = σ.support.card := by
      change ((finRotate m).extendDomain e).support.card = _
      rw [card_support_extend_domain, support_finRotate_of_le hm, Finset.card_univ, Fintype.card_fin]
    obtain ⟨g, hg⟩ := isConj_iff.mp (hr.isConj hσ hcard)
    let φ : Perm (Fin m) →* Perm α :=
      (MulAut.conj g).toMonoidHom.comp (extendDomainHom e)
    have hφ (p : Perm (Fin m)) : (φ p).support ⊆ σ.support := by
      rw [← hg]
      change (g * p.extendDomain e * g⁻¹).support ⊆ (g * r * g⁻¹).support
      rw [support_conj, support_conj, Finset.map_subset_map]
      change (p.extendDomain e).support ⊆ ((finRotate m).extendDomain e).support
      rw [support_extend_domain, support_extend_domain, Finset.map_subset_map,
        support_finRotate_of_le hm]
      exact Finset.subset_univ _
    have hb : (Fin.revPerm : Perm (Fin m)) ^ 2 = 1 := by
      rw [pow_two]
      exact Equiv.ext Fin.rev_rev
    have ha : (finRotate m * Fin.revPerm) ^ 2 = 1 := by
      cases m with
      | zero => exact Subsingleton.elim _ _
      | succ m =>
        rw [pow_two]
        apply Equiv.ext
        intro i
        simp only [mul_apply, Fin.revPerm_apply, finRotate_apply, Fin.rev_add, Fin.rev_rev,
          sub_add_cancel, one_apply]
    refine ⟨φ (finRotate m * Fin.revPerm), φ Fin.revPerm, ?_,
      by rw [← map_pow, ha, map_one], by rw [← map_pow, hb, map_one], hφ _, hφ _⟩
    rw [← map_mul, mul_assoc, ← pow_two, hb, mul_one]
    exact hg
  | induction_disjoint σ τ hd _ hσ hτ =>
    obtain ⟨a, b, hab, ha, hb, haS, hbS⟩ := hσ
    obtain ⟨c, d, hcd, hc, hdd, hcS, hddS⟩ := hτ
    have hsupport (x y : Perm α) (hx : x.support ⊆ σ.support)
        (hy : y.support ⊆ τ.support) : (x * y).support ⊆ (σ * τ).support := by
      rw [hd.support_mul]
      exact (support_mul_le _ _).trans (Finset.union_subset_union hx hy)
    refine ⟨a * c, b * d, ?_, ?_, ?_, hsupport _ _ haS hcS, hsupport _ _ hbS hddS⟩
    · calc
        a * c * (b * d) = a * (c * b) * d := by simp only [mul_assoc]
        _ = (a * b) * (c * d) := by
          rw [← (hd.mono hbS hcS).commute.eq]
          simp only [mul_assoc]
        _ = σ * τ := by rw [hab, hcd]
    · rw [(hd.mono haS hcS).commute.mul_pow, ha, hc, mul_one]
    · rw [(hd.mono hbS hddS).commute.mul_pow, hb, hdd, mul_one]

private theorem swap_commutes_involution {α : Type*} [DecidableEq α] (p : Perm α)
    (hp : p ^ 2 = 1) (x : α) : Commute p (swap x (p x)) := by
  have hx : p (p x) = x := by
    simpa only [pow_two, mul_apply, one_apply] using DFunLike.congr_fun hp x
  show p * swap x (p x) = swap x (p x) * p
  rw [mul_swap_eq_swap_mul, hx, swap_comm (p x) x]

/-- The two reflections can be corrected to even involutions using one auxiliary
transposition disjoint from the two sign corrections. -/
private theorem four_even_involutions {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 6 ≤ Fintype.card α) (σ : alternatingGroup α) :
    ∃ a b c d : alternatingGroup α,
      a * b * c * d = σ ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ d ^ 2 = 1 := by
  classical
  obtain ⟨p, q, hpq, hp, hq, -, -⟩ := two_involutions (σ : Perm α)
  have he : p.sign * q.sign = 1 := by
    rw [← Perm.sign_mul, hpq]
    exact mem_alternatingGroup.mp σ.property
  rcases Int.units_eq_one_or p.sign with hps | hps
  · have hqs : q.sign = 1 := by simpa [hps] using he
    refine ⟨⟨p, mem_alternatingGroup.mpr hps⟩, 1, 1, ⟨q, mem_alternatingGroup.mpr hqs⟩,
      ?_, Subtype.ext hp, by simp, by simp, Subtype.ext hq⟩
    apply Subtype.ext
    simpa using hpq
  · have hqs : q.sign = -1 := by
      rcases Int.units_eq_one_or q.sign with h | h
      · simp [hps, h] at he
      · exact h
    have hpn : p ≠ 1 := fun h => by simp [h] at hps
    have hqn : q ≠ 1 := fun h => by simp [h] at hqs
    have moved (g : Perm α) (hg : g ≠ 1) : ∃ x, x ≠ g x := by
      by_contra! h
      exact hg (Equiv.ext fun x => (h x).symm)
    obtain ⟨x, hx⟩ := moved p hpn
    obtain ⟨y, hy⟩ := moved q hqn
    let s : Finset α := {x, p x, y, q y}
    have hs : s.card ≤ 4 := by
      have h₁ := Finset.card_insert_le x ({p x, y, q y} : Finset α)
      have h₂ := Finset.card_insert_le (p x) ({y, q y} : Finset α)
      have h₃ := Finset.card_insert_le y ({q y} : Finset α)
      simp only [Finset.card_singleton] at h₃
      exact show ({x, p x, y, q y} : Finset α).card ≤ 4 by omega
    have hm : 1 < sᶜ.card := by
      rw [Finset.card_compl]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hm
    have hu' : u ∉ s := Finset.mem_compl.1 hu
    have hv' : v ∉ s := Finset.mem_compl.1 hv
    let t := swap u v
    let l := swap x (p x)
    let r := swap y (q y)
    have hl : l.sign = -1 := sign_swap hx
    have hr : r.sign = -1 := sign_swap hy
    have ht : t.sign = -1 := sign_swap huv
    have hlp : Commute p l := swap_commutes_involution p hp x
    have hrq : Commute r q := (swap_commutes_involution q hq y).symm
    have hlt : Commute l t := by
      apply Disjoint.commute (disjoint_swap_swap _)
      simp [s] at hu' hv'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      grind
    have htr : Commute t r := by
      apply Disjoint.commute (disjoint_swap_swap _)
      simp [s] at hu' hv'
      simp [hy, huv, hu', hv']
    have hls : l ^ 2 = 1 := by simp [l, pow_two]
    have hrs : r ^ 2 = 1 := by simp [r, pow_two]
    have hts : t ^ 2 = 1 := by simp [t, pow_two]
    refine ⟨⟨p * l, by simp [mem_alternatingGroup, hps, hl]⟩,
      ⟨l * t, by simp [mem_alternatingGroup, hl, ht]⟩,
      ⟨t * r, by simp [mem_alternatingGroup, ht, hr]⟩,
      ⟨r * q, by simp [mem_alternatingGroup, hr, hqs]⟩, ?_,
      Subtype.ext (by change (p * l) ^ 2 = 1; rw [hlp.mul_pow, hp, hls, mul_one]),
      Subtype.ext (by change (l * t) ^ 2 = 1; rw [hlt.mul_pow, hls, hts, mul_one]),
      Subtype.ext (by change (t * r) ^ 2 = 1; rw [htr.mul_pow, hts, hrs, mul_one]),
      Subtype.ext (by change (r * q) ^ 2 = 1; rw [hrq.mul_pow, hrs, hq, mul_one])⟩
    apply Subtype.ext
    change (p * l) * (l * t) * (t * r) * (r * q) = ↑σ
    calc
      _ = p * (l ^ 2) * (t ^ 2) * (r ^ 2) * q := by simp only [pow_two, mul_assoc]
      _ = σ := by simp [hls, hts, hrs, hpq]

private theorem involution_support_card {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} (hp : p ^ 2 = 1) : p.support.card = 2 * p.cycleType.card := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  calc
    p.support.card = p.cycleType.sum := p.sum_cycleType.symm
    _ = (Multiset.replicate p.cycleType.card 2).sum :=
      congrArg Multiset.sum (cycleType_of_pow_prime_eq_one hp)
    _ = 2 * p.cycleType.card := by simp [Nat.mul_comm]

private theorem involutions_conj {α : Type*} [Fintype α] [DecidableEq α] {p q : Perm α}
    (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hcard : p.support.card = q.support.card) :
    IsConj p q := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : p.cycleType.card = q.cycleType.card := by
    rw [involution_support_card hp, involution_support_card hq] at hcard
    omega
  apply isConj_of_cycleType_eq
  rw [cycleType_of_pow_prime_eq_one hp, cycleType_of_pow_prime_eq_one hq, he]

private theorem transport_support_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (p : Perm α) :
    (e.permCongrHom p).support.card = p.support.card := by
  have he : (e.permCongrHom p).support = p.support.map e.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [mem_support, Finset.mem_map, Equiv.toEmbedding_apply,
      e.injective.eq_iff, exists_eq_right]
    change e (p (e.symm (e y))) ≠ e y ↔ p y ≠ y
    simp
  rw [he, Finset.card_map]

private abbrev MatchingPoints (k l : ℕ) := (Fin k × Bool × Bool) ⊕ (Fin l × Bool)

private def matchingA (k l : ℕ) : Perm (MatchingPoints k l) :=
  involutionPerm
    (fun
      | .inl (i, a, b) => .inl (i, !a, b)
      | .inr (i, a) => .inr (i, !a))
    (by rintro (⟨i, a, b⟩ | ⟨i, a⟩) <;> simp)

private def matchingB (k l : ℕ) : Perm (MatchingPoints k l) :=
  involutionPerm
    (fun
      | .inl (i, a, b) => .inl (i, a, !b)
      | .inr (i, a) => .inr (i, !a))
    (by rintro (⟨i, a, b⟩ | ⟨i, a⟩) <;> simp)

private theorem canonical_matchings (k l : ℕ) :
    ∃ a b : Perm (MatchingPoints k l),
      a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ (a * b) ^ 2 = 1 ∧
      (∀ x, a x ≠ x) ∧ (∀ x, b x ≠ x) ∧ (a * b).support.card = 4 * k := by
  refine ⟨matchingA k l, matchingB k l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_two]
    apply Equiv.ext
    rintro (⟨i, a, b⟩ | ⟨i, a⟩)
    · change Sum.inl (i, !(!a), b) = Sum.inl (i, a, b)
      simp
    · change Sum.inr (i, !(!a)) = Sum.inr (i, a)
      simp
  · rw [pow_two]
    apply Equiv.ext
    rintro (⟨i, a, b⟩ | ⟨i, a⟩)
    · change Sum.inl (i, a, !(!b)) = Sum.inl (i, a, b)
      simp
    · change Sum.inr (i, !(!a)) = Sum.inr (i, a)
      simp
  · rw [pow_two]
    apply Equiv.ext
    rintro (⟨i, a, b⟩ | ⟨i, a⟩)
    · change Sum.inl (i, !(!a), !(!b)) = Sum.inl (i, a, b)
      simp
    · change Sum.inr (i, !(!(!(!a)))) = Sum.inr (i, a)
      simp
  · rintro (⟨i, a, b⟩ | ⟨i, a⟩)
    · change Sum.inl (i, !a, b) ≠ Sum.inl (i, a, b)
      cases a <;> simp
    · change Sum.inr (i, !a) ≠ Sum.inr (i, a)
      cases a <;> simp
  · rintro (⟨i, a, b⟩ | ⟨i, a⟩)
    · change Sum.inl (i, a, !b) ≠ Sum.inl (i, a, b)
      cases b <;> simp
    · change Sum.inr (i, !a) ≠ Sum.inr (i, a)
      cases a <;> simp
  · let e : (Fin k × Bool × Bool) ↪ MatchingPoints k l :=
      ⟨Sum.inl, Sum.inl_injective⟩
    have hs : (matchingA k l * matchingB k l).support = Finset.univ.map e := by
      ext (⟨i, a, b⟩ | ⟨i, a⟩)
      · rw [mem_support]
        change Sum.inl (i, !a, !b) ≠ Sum.inl (i, a, b) ↔ _
        cases a <;> simp [e]
      · rw [mem_support]
        change Sum.inr (i, !(!a)) ≠ Sum.inr (i, a) ↔ _
        simp [e]
    rw [hs, Finset.card_map, Finset.card_univ]
    simp
    omega

/-- On each pair of transpositions use the other two matchings of its four points.
On pairs of fixed points use the same matching twice. -/
private theorem two_matchings {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ∣ Fintype.card α) (p : alternatingGroup α) (hp : p ^ 2 = 1) :
    ∃ a b : Perm α, a * b = (p : Perm α) ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧
      (∀ x, a x ≠ x) ∧ (∀ x, b x ≠ x) := by
  let σ : Perm α := p
  have hσ : σ ^ 2 = 1 := congrArg Subtype.val hp
  have hs := involution_support_card hσ
  have hsign : σ.sign = 1 := mem_alternatingGroup.mp p.property
  have hpow : σ.sign = (-1) ^ σ.cycleType.card := by
    rw [sign_of_pow_two_eq_one hσ, card_fixedPoints, sum_cycleType,
      Nat.sub_sub_self σ.support.card_le_univ, hs]
    simp
  have heven : Even σ.cycleType.card := by
    rcases Nat.even_or_odd σ.cycleType.card with h | h
    · exact h
    · rw [h.neg_one_pow] at hpow
      rw [hsign] at hpow
      norm_num at hpow
  obtain ⟨k, hk⟩ := heven
  have h4 : σ.support.card = 4 * k := by omega
  have hle : σ.support.card ≤ Fintype.card α := σ.support.card_le_univ
  let l := (Fintype.card α - 4 * k) / 2
  have hl : 4 * k + 2 * l = Fintype.card α := by
    obtain ⟨t, ht⟩ := hα
    dsimp [l]
    omega
  let e : MatchingPoints k l ≃ α := Fintype.equivOfCardEq (by
    simp only [MatchingPoints, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega)
  obtain ⟨a, b, ha, hb, hab, haf, hbf, hcards⟩ := canonical_matchings k l
  let q := e.permCongrHom (a * b)
  have hq : q ^ 2 = 1 := by rw [← map_pow, hab, map_one]
  have hc : q.support.card = σ.support.card := by rw [transport_support_card, hcards, h4]
  obtain ⟨g, hg⟩ := isConj_iff.mp (involutions_conj hq hσ hc)
  let φ : Perm (MatchingPoints k l) →* Perm α :=
    (MulAut.conj g).toMonoidHom.comp e.permCongrHom.toMonoidHom
  have hφ (z : Perm (MatchingPoints k l)) (hf : ∀ x, z x ≠ x) (x : α) : φ z x ≠ x := by
    intro heq
    change g (e (z (e.symm (g⁻¹ x)))) = x at heq
    have hxe : g (e (e.symm (g⁻¹ x))) = x := by simp
    exact hf _ (e.injective (g.injective (heq.trans hxe.symm)))
  exact ⟨φ a, φ b, (map_mul φ a b).symm.trans hg, by rw [← map_pow, ha, map_one],
    by rw [← map_pow, hb, map_one], hφ a haf, hφ b hbf⟩

private theorem matching_conj_even {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) (c : alternatingGroup α) (hc : (c : Perm α) ^ 2 = 1)
    (hcf : ∀ y, (c : Perm α) y ≠ y) (a : Perm α) (ha : a ^ 2 = 1)
    (haf : ∀ y, a y ≠ y) :
    ∃ g : alternatingGroup α, (g * c * g⁻¹ : alternatingGroup α).val = a := by
  have hs (p : Perm α) (hf : ∀ x, p x ≠ x) : p.support = Finset.univ := by
    ext y
    simp [mem_support, hf]
  obtain ⟨g, hg⟩ := isConj_iff.mp
    (involutions_conj hc ha (by rw [hs c hcf, hs a haf]))
  rcases Int.units_eq_one_or g.sign with hgs | hgs
  · exact ⟨⟨g, mem_alternatingGroup.mpr hgs⟩, hg⟩
  · let t := swap x ((c : Perm α) x)
    have ht : t.sign = -1 := sign_swap (hcf x).symm
    have htcomm : Commute t (c : Perm α) := (swap_commutes_involution c hc x).symm
    refine ⟨⟨g * t, by simp [mem_alternatingGroup, hgs, ht]⟩, ?_⟩
    change g * t * (c : Perm α) * (g * t)⁻¹ = a
    calc
      _ = g * (t * (c : Perm α)) * t⁻¹ * g⁻¹ := by simp [mul_assoc]
      _ = g * (c : Perm α) * g⁻¹ := by rw [htcomm.eq]; group
      _ = a := hg

private theorem points_card (n : ℕ) :
    6 ≤ Fintype.card (Points n) ∧ 2 ∣ Fintype.card (Points n) := by
  have hvec : 2 ≤ Fintype.card (Vector n) := by
    simpa using Fintype.card_le_of_injective (fun b : Bool => fun _ : Prefix n => b)
      (fun _ _ h => congrFun h (fun _ => false))
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  omega

private theorem factor_involution {n : ℕ} (p : Factor n) (hp : p ^ 2 = 1) :
    ∃ a b : Factor n, (a * flip n * a⁻¹) * (b * flip n * b⁻¹) = p := by
  obtain ⟨x, y, hxy, hx, hy, hxf, hyf⟩ := two_matchings (points_card n).2 p hp
  let v : Points n := ((fun _ => false, false), false)
  obtain ⟨a, ha⟩ := matching_conj_even v (flip n) (flip_square n) (flip_ne_fixed n) x hx hxf
  obtain ⟨b, hb⟩ := matching_conj_even v (flip n) (flip_square n) (flip_ne_fixed n) y hy hyf
  refine ⟨a, b, Subtype.ext ?_⟩
  change (a * flip n * a⁻¹ : Factor n).val * (b * flip n * b⁻¹ : Factor n).val = p.val
  rw [ha, hb, hxy]

private theorem tendsto_all_tails {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [SecondCountableTopology P] (h : K →* P) (x : K) :
    Tendsto (fun n => h (tail x n)) atTop (𝓝 1) := by
  let good : Subgroup K :=
    { carrier := {x | Tendsto (fun n => h (tail x n)) atTop (𝓝 1)}
      one_mem' := by
        have h1 (k : ℕ) : tail (1 : K) k = 1 := by funext n; simp [tail]
        simp only [mem_ofPred_eq, h1, map_one, tendsto_const_nhds]
      mul_mem' := by
        intro a b ha hb
        have he (k : ℕ) : tail (a * b) k = tail a k * tail b k := by
          funext n
          by_cases hkn : k ≤ n <;> simp [tail, hkn]
        simpa only [mem_ofPred_eq, he, map_mul, one_mul] using ha.mul hb
      inv_mem' := by
        intro a ha
        have he (k : ℕ) : tail a⁻¹ k = (tail a k)⁻¹ := by
          funext n
          by_cases hkn : k ≤ n <;> simp [tail, hkn]
        simpa only [mem_ofPred_eq, he, map_inv, inv_one] using ha.inv }
  have hconj (g : K) : g * flip * g⁻¹ ∈ good := by
    have he (k : ℕ) : tail (g * flip * g⁻¹) k = g * tail flip k * g⁻¹ := by
      funext n
      by_cases hkn : k ≤ n <;> simp [tail, hkn]
    change Tendsto (fun k => h (tail (g * flip * g⁻¹) k)) atTop (𝓝 1)
    simpa only [he, map_mul, map_inv, mul_one, mul_inv_cancel] using
      ((tendsto_flip h).const_mul (h g)).mul_const (h g)⁻¹
  have hinv (y : K) (hy : ∀ n, (y n) ^ 2 = 1) : y ∈ good := by
    choose a b hab using fun n => factor_involution (y n) (hy n)
    have he : (a * flip * a⁻¹) * (b * flip * b⁻¹) = y := funext hab
    rw [← he]
    exact good.mul_mem (hconj a) (hconj b)
  choose a b c d habcd ha hb hc hd using fun n =>
    four_even_involutions (points_card n).1 (x n)
  have he : a * b * c * d = x := funext habcd
  change x ∈ good
  rw [← he]
  exact good.mul_mem (good.mul_mem (good.mul_mem (hinv a ha) (hinv b hb)) (hinv c hc)) (hinv d hd)

private theorem flip_ne_one (n : ℕ) : flip n ≠ 1 := by
  intro h
  let x : Points n := ((fun _ => false, false), false)
  apply flip_ne_fixed n x
  rw [h]
  rfl

private instance : Infinite K := by
  classical
  let f (k : ℕ) : K := fun n => if k = n then flip n else 1
  apply Infinite.of_injective f
  intro a b h
  by_contra hab
  exact flip_ne_one a (by simpa [f, Ne.symm hab] using congrFun h a)

end

end OMA.Mo269124

open OMA.Mo269124 in
open scoped OMA.Mo269124 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269124.main) := by
  intro positive
  obtain ⟨P, _, _, _, _, h, hdiscont⟩ := positive (ULift K)
  let e : K ≃* ULift K := MulEquiv.ulift.symm
  let f := h.comp e.toMonoidHom
  have hf : Continuous f := continuous_of_tails f (tendsto_all_tails f)
  exact hdiscont (hf.comp continuous_uliftDown)
