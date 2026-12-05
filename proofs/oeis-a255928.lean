import OMAStatements.S_oeis_a255928

namespace OMA.P_oeis_a255928

open OMA.S_oeis_a255928
open PowerSeries

/-! ## Step 1: Combinatorial interpretation `u255928 m n = ∑_{s=0}^n m^s * q33 n s` -/

/-- Surjective functions `Fin (2 * n) → Fin s` whose fibers all have even cardinality. -/
private def q29 (n s : ℕ) : Type :=
  { f : Fin (2 * n) → Fin s //
    Function.Surjective f ∧ ∀ j : Fin s, Even (Finset.univ.filter (fun x => f x = j)).card }

private noncomputable instance (n s : ℕ) : Fintype (q29 n s) := by
  unfold q29; infer_instance

private noncomputable def q33 (n s : ℕ) : ℕ :=
  Fintype.card (q29 n s)

private lemma q21 : q33 0 0 = 1 := by
  unfold q33 q29
  have huniq : Unique { f : Fin 0 → Fin 0 //
      Function.Surjective f ∧ ∀ j : Fin 0, Even (Finset.univ.filter (fun x => f x = j)).card } :=
    { default := ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x) }
  exact Fintype.card_unique

private lemma q22 (s : ℕ) : q33 0 (s + 1) = 0 := by
  unfold q33
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hsurj, _⟩ => ?_⟩
  obtain ⟨x, _⟩ := hsurj 0
  exact Fin.elim0 x

private lemma q23 (n : ℕ) : q33 (n + 1) 0 = 0 := by
  unfold q33
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, _, _⟩ => Fin.elim0 (f ⟨0, by omega⟩)⟩

private lemma q17 {n s : ℕ} (h : n < s) : q33 n s = 0 := by
  unfold q33
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hsurj, heven⟩ => ?_⟩
  have hsum : ∑ j : Fin s, (Finset.univ.filter (fun x => f x = j)).card = 2 * n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (f x))
    simpa [Fintype.card_fin] using hcard.symm
  have hge2 : ∀ j : Fin s, 2 ≤ (Finset.univ.filter (fun x => f x = j)).card := by
    intro j
    obtain ⟨x, hx⟩ := hsurj j
    have hpos : 0 < (Finset.univ.filter (fun x => f x = j)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨t, ht⟩ := heven j
    omega
  have hlb : 2 * s ≤ ∑ j : Fin s, (Finset.univ.filter (fun x => f x = j)).card := by
    calc
      2 * s = ∑ _j : Fin s, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin s, (Finset.univ.filter (fun x => f x = j)).card :=
            Finset.sum_le_sum fun j _ => hge2 j
  omega

/-- For a fixed subset `A ⊆ Fin (2*n)` of size `2*k < 2*n`, the fiber of `q29 n (s+1)`
consisting of functions whose non-zero support is `A` is in bijection with `q29 k s`. -/
private noncomputable def q18 {n k s : ℕ} (hk : k < n)
    (A : Finset (Fin (2 * n))) (hA : A.card = 2 * k) :
    { f : q29 n (s + 1) // Finset.univ.filter (fun x => f.1 x ≠ 0) = A } ≃ q29 k s := by
  classical
  let e : Fin (2 * k) ≃o A := A.orderIsoOfFin hA
  refine {
    toFun := fun ⟨⟨f, hsurj, heven⟩, hsupp⟩ => by
      let g : Fin (2 * k) → Fin s := fun i =>
        (f (e i).1).pred (by
          have hmem : (e i).1 ∈ Finset.univ.filter (fun x => f x ≠ 0) := hsupp.symm ▸ (e i).2
          exact (Finset.mem_filter.mp hmem).2)
      have hgsurj : Function.Surjective g := by
        intro j
        obtain ⟨x, hx⟩ := hsurj j.succ
        have hxA : x ∈ A := by
          rw [← hsupp]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change f x ≠ 0
          rw [hx]
          exact Fin.succ_ne_zero j
        refine ⟨e.symm ⟨x, hxA⟩, ?_⟩
        simp [g, hx]
      have hgeven : ∀ j : Fin s, Even (Finset.univ.filter (fun i => g i = j)).card := by
        intro j
        have hcard_eq : (Finset.univ.filter (fun i : Fin (2 * k) => g i = j)).card =
            (Finset.univ.filter (fun x : Fin (2 * n) => f x = j.succ)).card := by
          apply Finset.card_bij (fun i _ => (e i).1)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hmem : (e i).1 ∈ Finset.univ.filter (fun x => f x ≠ 0) := hsupp.symm ▸ (e i).2
            have hne : f (e i).1 ≠ 0 := (Finset.mem_filter.mp hmem).2
            have : (f (e i).1).pred hne = j := hi
            rw [← Fin.succ_pred (f (e i).1) hne, this]
          · intro i1 _ i2 _ heq
            exact e.injective (Subtype.ext heq)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxA : x ∈ A := by
              rw [← hsupp]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change f x ≠ 0
              rw [hx]
              exact Fin.succ_ne_zero j
            refine ⟨e.symm ⟨x, hxA⟩, ?_, by simp⟩
            simp [g, hx]
        rw [hcard_eq]
        exact heven j.succ
      exact ⟨g, hgsurj, hgeven⟩
    invFun := fun ⟨g, hgsurj, hgeven⟩ => by
      let f : Fin (2 * n) → Fin (s + 1) := fun x =>
        if hx : x ∈ A then (g (e.symm ⟨x, hx⟩)).succ else 0
      have hsupp : Finset.univ.filter (fun x => f x ≠ 0) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with hx
        · simp [hx, Fin.succ_ne_zero]
        · simp [hx]
      have hfsurj : Function.Surjective f := by
        intro j
        refine Fin.cases ?_ ?_ j
        · have hlt : A.card < (Finset.univ : Finset (Fin (2 * n))).card := by
            rw [hA, Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨x, _, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨x, by simp [f, hxA]⟩
        · intro j'
          obtain ⟨i, hi⟩ := hgsurj j'
          refine ⟨(e i).1, ?_⟩
          simp [f, (e i).2, hi]
      have hfeven : ∀ j : Fin (s + 1), Even (Finset.univ.filter (fun x => f x = j)).card := by
        intro j
        refine Fin.cases ?_ ?_ j
        · have hflt : Finset.univ.filter (fun x : Fin (2 * n) => f x = 0) = Aᶜ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, f]
            split_ifs with hx
            · simp [Fin.succ_ne_zero, hx]
            · simp [hx]
          rw [hflt, Finset.card_compl, Fintype.card_fin, hA]
          exact ⟨n - k, by omega⟩
        · intro j'
          have hcard_eq : (Finset.univ.filter (fun x : Fin (2 * n) => f x = j'.succ)).card =
              (Finset.univ.filter (fun i : Fin (2 * k) => g i = j')).card := by
            symm
            apply Finset.card_bij (fun i _ => (e i).1)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              simp [f, (e i).2, hi]
            · intro i1 _ i2 _ heq
              exact e.injective (Subtype.ext heq)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hx
              by_cases hxA : x ∈ A
              · rw [dif_pos hxA] at hx
                refine ⟨e.symm ⟨x, hxA⟩, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact Fin.succ_injective _ hx
              · rw [dif_neg hxA] at hx
                exact absurd hx.symm (Fin.succ_ne_zero j')
          rw [hcard_eq]
          exact hgeven j'
      exact ⟨⟨f, hfsurj, hfeven⟩, hsupp⟩
    left_inv := fun ⟨⟨f, hsurj, heven⟩, hsupp⟩ => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      dsimp only
      split_ifs with hx
      · have hmem : x ∈ Finset.univ.filter (fun y => f y ≠ 0) := hsupp.symm ▸ hx
        have hne : f x ≠ 0 := (Finset.mem_filter.mp hmem).2
        simp only [OrderIso.apply_symm_apply, Fin.succ_pred]
      · have hnot : x ∉ Finset.univ.filter (fun y => f y ≠ 0) := hsupp.symm ▸ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot.symm
    right_inv := fun ⟨g, hgsurj, hgeven⟩ => by
      apply Subtype.ext
      funext i
      dsimp only
      apply Fin.succ_injective
      rw [Fin.succ_pred, dif_pos (e i).2]
      simp
  }

private lemma q28 (n s : ℕ) :
    q33 n (s + 1) = ∑ k ∈ Finset.range n, Nat.choose (2 * n) (2 * k) * q33 k s := by
  classical
  unfold q33
  let supp : q29 n (s + 1) → Finset (Fin (2 * n)) :=
    fun f => Finset.univ.filter (fun x => f.1 x ≠ 0)
  let validSets : Finset (Finset (Fin (2 * n))) :=
    (Finset.range n).biUnion fun k => (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * k)
  have hmaps : ∀ f ∈ (Finset.univ : Finset (q29 n (s + 1))), supp f ∈ validSets := by
    intro ⟨f, hsurj, heven⟩ _
    have hcomp : (supp ⟨f, hsurj, heven⟩).card +
        (Finset.univ.filter (fun x : Fin (2 * n) => f x = 0)).card = 2 * n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
        (p := fun x => f x = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      linarith
    have h0pos : 0 < (Finset.univ.filter (fun x : Fin (2 * n) => f x = 0)).card := by
      obtain ⟨x, hx⟩ := hsurj 0
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨t0, ht0⟩ := heven 0
    simp only [validSets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨(supp ⟨f, hsurj, heven⟩).card / 2, by omega, by omega⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hconst : ∀ A ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * k),
        (Finset.univ.filter (fun f : q29 n (s + 1) => supp f = A)).card =
          Fintype.card (q29 k s) := by
      intro A hA
      have hAcard : A.card = 2 * k := (Finset.mem_powersetCard.mp hA).2
      rw [← Fintype.card_coe]
      have heq1 : { f : q29 n (s + 1) // f ∈ Finset.univ.filter (fun f => supp f = A) } ≃
          { f : q29 n (s + 1) // supp f = A } :=
        Equiv.subtypeEquivRight fun f => by simp
      exact Fintype.card_congr (heq1.trans (q18 hklt A hAcard))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have h1 := (Finset.mem_powersetCard.mp hA1).2
    have h2 := (Finset.mem_powersetCard.mp hA2).2
    omega

private lemma q13 (m : ℤ) (n : ℕ) :
    u255928 m n = ∑ s ∈ Finset.range (n + 1), m ^ s * (q33 n s : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [u255928, q21]
    | succ n =>
      rw [u255928, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * u255928 m k)]
      have hih :
          (∑ k ∈ Finset.range (n + 1),
            (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * u255928 m k) =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) *
              ∑ s ∈ Finset.range (n + 1), m ^ s * (q33 k s : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        rw [ih k hklt]
        congr 1
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro s _ hnot
        have hlt : k < s := by simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [q17 hlt]
        simp
      rw [hih]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_range_succ' (fun s => m ^ s * (q33 (n + 1) s : ℤ)) (n + 1)]
      rw [q23, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro s _
      rw [q28 (n + 1) s, Nat.cast_sum, pow_succ', mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring

/-! ## Step 2: Cyclic group action lemma on `ZMod M` and Gauss congruence for `q33` -/

/-- For any finite type `α` with a `MulAction` of `Multiplicative (ZMod M)` where `M = p ^ e * t`
(`p` prime, `e ≥ 1`, `t ≥ 1`), let `h₀ : ZMod M := (p ^ (e - 1) * t : ℕ)`.
Then `p ^ e` divides `Fintype.card α - Fintype.card {x : α // Multiplicative.ofAdd h₀ • x = x}`. -/
private lemma q7 {M p e t : ℕ} [NeZero M] (hp : p.Prime)
    (he : 1 ≤ e) (ht : 1 ≤ t) (hM : M = p ^ e * t)
    {α : Type*} [Fintype α] [DecidableEq α]
    [MulAction (Multiplicative (ZMod M)) α] :
    let h₀ : Multiplicative (ZMod M) := Multiplicative.ofAdd ((p ^ (e - 1) * t : ℕ) : ZMod M)
    p ^ e ∣ (Fintype.card α - Fintype.card { x : α // h₀ • x = x }) := by
  classical
  intro h₀
  let G := Multiplicative (ZMod M)
  -- Restrict action to non-fixed points `β = { x : α // h₀ • x ≠ x }`
  let β := { x : α // h₀ • x ≠ x }
  have hcard_split : Fintype.card α = Fintype.card { x : α // h₀ • x = x } + Fintype.card β := by
    have h1 := Fintype.card_subtype_compl (p := fun x : α => h₀ • x = x)
    have h2 : Fintype.card { x : α // h₀ • x = x } ≤ Fintype.card α := Fintype.card_subtype_le _
    change Fintype.card α = Fintype.card { x : α // h₀ • x = x } + Fintype.card { x : α // ¬ h₀ • x = x }
    omega
  have hsub : Fintype.card α - Fintype.card { x : α // h₀ • x = x } = Fintype.card β := by omega
  rw [hsub]
  -- `G` is commutative, so `h₀ • (g • x) = g • (h₀ • x)`, hence `β` is `G`-invariant!
  have hinv : ∀ (g : G) (x : α), h₀ • x ≠ x → h₀ • (g • x) ≠ g • x := by
    intro g x hne heq
    apply hne
    have hcomm : g • (h₀ • x) = g • x := by
      rw [← mul_smul, mul_comm g h₀, mul_smul, heq]
    exact MulAction.injective g hcomm
  letI : MulAction G β := {
    smul := fun g x => ⟨g • x.1, hinv g x.1 x.2⟩
    one_smul := fun x => Subtype.ext (one_smul G x.1)
    mul_smul := fun g1 g2 x => Subtype.ext (mul_smul g1 g2 x.1)
  }
  -- Decompose `β` into orbits of `G`; every orbit has cardinality divisible by `p ^ e`!
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G β), Fintype.card_sigma]
  apply Finset.dvd_sum
  intro ω _
  set x : β := ω.out
  -- Orbit-stabilizer: `card (orbit x) * card (stabilizer x) = card G = M`
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have hcardG : Fintype.card G = M := by
    change Fintype.card (Multiplicative (ZMod M)) = M
    rw [Fintype.card_multiplicative, ZMod.card M]
  have hos' : Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) = p ^ e * t :=
    (hos.trans hcardG).trans hM
  -- Show `¬ p ∣ Fintype.card (MulAction.stabilizer G x)`!
  have hndvd : ¬ p ∣ Fintype.card (MulAction.stabilizer G x) := by
    intro hpS
    -- By Cauchy's theorem, `stabilizer G x` has an element of order `p`!
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨s, hs⟩, hord⟩ := exists_prime_orderOf_dvd_card p hpS
    have hordG : orderOf s = p := by
      simpa [Subgroup.orderOf_mk] using hord
    -- In `ZMod M`, `s = ofAdd a` with `p • a = 0` and `a ≠ 0`
    let a : ZMod M := Multiplicative.toAdd s
    have hpa : p • a = 0 := by
      have h1 : s ^ p = 1 := by rw [← hordG, pow_orderOf_eq_one]
      have h2 := congrArg Multiplicative.toAdd h1
      rw [toAdd_pow, toAdd_one] at h2
      exact h2
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hs1 : s = 1 := by
        have : Multiplicative.toAdd s = 0 := ha0
        exact Multiplicative.toAdd.injective (by simpa using this)
      rw [hs1, orderOf_one] at hordG
      exact hp.ne_one hordG.symm
    -- `p * a.val ≡ 0 (mod M)` with `M = p * (p^(e-1) * t)`, so `(p^(e-1) * t) ∣ a.val`
    have hMsplit : M = p * (p ^ (e - 1) * t) := by
      rw [hM, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
    have hdvdM : M ∣ p * a.val := by
      have : ((p * a.val : ℕ) : ZMod M) = 0 := by
        push_cast
        simpa [nsmul_eq_mul] using hpa
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have hdvd_a : p ^ (e - 1) * t ∣ a.val := by
      have hdvdM' : p * (p ^ (e - 1) * t) ∣ p * a.val :=
        dvd_trans (dvd_of_eq hMsplit.symm) hdvdM
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvdM'
    obtain ⟨c, hc⟩ := hdvd_a
    have hc_lt : c < p := by
      have hlt : a.val < M := ZMod.val_lt a
      have hlt' : p ^ (e - 1) * t * c < p * (p ^ (e - 1) * t) := by
        rw [← hc, ← hMsplit]; exact hlt
      have hpos : 0 < p ^ (e - 1) * t := Nat.mul_pos (pow_pos hp.pos _) (by omega)
      nlinarith
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply ha_ne
      have : a.val = 0 := by rw [hc, hc0, mul_zero]
      exact (ZMod.val_eq_zero a).mp this
    -- Since `1 ≤ c < p` and `p` is prime, `(c : ZMod p) ≠ 0`, so `k = ((c : ZMod p)⁻¹).val` gives `p ∣ k * c - 1`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p ∣ k * c - 1 ∧ 1 ≤ k * c := by
      have hc_z : (c : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff c p).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      let k := ((c : ZMod p)⁻¹).val
      have hkc_z : ((k * c : ℕ) : ZMod p) = 1 := by
        push_cast
        simp only [k, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc_z]
      have hkc_pos : 1 ≤ k * c := by
        by_contra h0
        have : k * c = 0 := by omega
        rw [this, Nat.cast_zero] at hkc_z
        exact zero_ne_one hkc_z
      refine ⟨k, ?_, hkc_pos⟩
      have hsub0 : ((k * c - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hkc_pos, hkc_z, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    -- Then `s ^ k = h₀`, contradicting `h₀ ∉ stabilizer`!
    have hsk_eq : s ^ k = h₀ := by
      apply Multiplicative.toAdd.injective
      change k • a = ((p ^ (e - 1) * t : ℕ) : ZMod M)
      rw [nsmul_eq_mul]
      have ha_cast : a = ((a.val : ℕ) : ZMod M) := (ZMod.natCast_zmod_val a).symm
      rw [ha_cast, hc]
      have hdiff : M ∣ (k * (p ^ (e - 1) * t * c) - p ^ (e - 1) * t) := by
        obtain ⟨q, hq⟩ := hk.1
        have hle : p ^ (e - 1) * t ≤ k * (p ^ (e - 1) * t * c) := by
          calc
            p ^ (e - 1) * t = 1 * (p ^ (e - 1) * t) := (one_mul _).symm
            _ ≤ (k * c) * (p ^ (e - 1) * t) := Nat.mul_le_mul_right _ hk.2
            _ = k * (p ^ (e - 1) * t * c) := by ring
        refine ⟨q, ?_⟩
        rw [hMsplit]
        zify [hle, hk.2] at hq ⊢
        nlinarith
      have heq_z : ((k * (p ^ (e - 1) * t * c) : ℕ) : ZMod M) = ((p ^ (e - 1) * t : ℕ) : ZMod M) := by
        have hle : p ^ (e - 1) * t ≤ k * (p ^ (e - 1) * t * c) := by
          calc
            p ^ (e - 1) * t = 1 * (p ^ (e - 1) * t) := (one_mul _).symm
            _ ≤ (k * c) * (p ^ (e - 1) * t) := Nat.mul_le_mul_right _ hk.2
            _ = k * (p ^ (e - 1) * t * c) := by ring
        rw [← sub_eq_zero, ← Nat.cast_sub hle]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiff
      simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using heq_z
    have hh0S : h₀ ∈ MulAction.stabilizer G x := by
      rw [← hsk_eq]
      exact Subgroup.pow_mem _ hs k
    have hfix : h₀ • x.1 = x.1 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hh0S)
    exact x.2 hfix
  -- Since `p ^ e ∣ card (orbit x) * card (stabilizer x)` and `Coprime (p ^ e) (card (stabilizer x))`:
  have hcop : Nat.Coprime (p ^ e) (Fintype.card (MulAction.stabilizer G x)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hdvd_prod : p ^ e ∣ Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) := by
    rw [hos']
    exact dvd_mul_right (p ^ e) t
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

/-- Surjective functions `ZMod N → Fin s` with all fibers of even cardinality. -/
private def q24 (N s : ℕ) [NeZero N] : Type :=
  { f : ZMod N → Fin s //
    Function.Surjective f ∧ ∀ j : Fin s, Even (Finset.univ.filter (fun x => f x = j)).card }

private noncomputable instance (N s : ℕ) [NeZero N] : Fintype (q24 N s) := by
  unfold q24; infer_instance

private lemma q20 (n s : ℕ) [NeZero (2 * n)] :
    Fintype.card (q24 (2 * n) s) = q33 n s := by
  classical
  unfold q33
  let e : ZMod (2 * n) ≃ Fin (2 * n) := (ZMod.finEquiv (2 * n)).symm.toEquiv
  apply Fintype.card_congr
  refine {
    toFun := fun ⟨f, hsurj, heven⟩ =>
      ⟨fun x => f (e.symm x), hsurj.comp e.symm.surjective, fun j => by
        have hcard : (Finset.univ.filter (fun x : Fin (2 * n) => f (e.symm x) = j)).card =
            (Finset.univ.filter (fun y : ZMod (2 * n) => f y = j)).card := by
          apply Finset.card_bij (fun x _ => e.symm x)
          · intro x hx; simpa using hx
          · intro x1 _ x2 _ h; exact e.symm.injective h
          · intro y hy; exact ⟨e y, by simpa using hy, by simp⟩
        rw [hcard]; exact heven j⟩
    invFun := fun ⟨g, hsurj, heven⟩ =>
      ⟨fun y => g (e y), hsurj.comp e.surjective, fun j => by
        have hcard : (Finset.univ.filter (fun y : ZMod (2 * n) => g (e y) = j)).card =
            (Finset.univ.filter (fun x : Fin (2 * n) => g x = j)).card := by
          apply Finset.card_bij (fun y _ => e y)
          · intro y hy; simpa using hy
          · intro y1 _ y2 _ h; exact e.injective h
          · intro x hx; exact ⟨e.symm x, by simpa using hx, by simp⟩
        rw [hcard]; exact heven j⟩
    left_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun y => by simp)
    right_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by simp)
  }

/-- Translation action of `Multiplicative (ZMod N)` on `q24 N s`. -/
private instance (N s : ℕ) [NeZero N] : MulAction (Multiplicative (ZMod N)) (q24 N s) where
  smul a f :=
    ⟨fun x => f.1 (x + Multiplicative.toAdd a),
     fun j => by
       obtain ⟨y, hy⟩ := f.2.1 j
       exact ⟨y - Multiplicative.toAdd a, by simpa using hy⟩,
     fun j => by
       have hcard :
           (Finset.univ.filter (fun x : ZMod N => f.1 (x + Multiplicative.toAdd a) = j)).card =
           (Finset.univ.filter (fun y : ZMod N => f.1 y = j)).card := by
         apply Finset.card_bij (fun x _ => x + Multiplicative.toAdd a)
         · intro x hx; simpa using hx
         · intro x1 _ x2 _ h; exact add_right_cancel h
         · intro y hy
           exact ⟨y - Multiplicative.toAdd a, by simpa using hy, sub_add_cancel _ _⟩
       rw [hcard]
       exact f.2.2 j⟩
  one_smul f := Subtype.ext (funext fun x => by
    show f.1 (x + Multiplicative.toAdd (1 : Multiplicative (ZMod N))) = f.1 x
    rw [toAdd_one, add_zero])
  mul_smul a b f := Subtype.ext (funext fun x => by
    show f.1 (x + Multiplicative.toAdd (a * b)) =
      f.1 ((x + Multiplicative.toAdd a) + Multiplicative.toAdd b)
    rw [toAdd_mul, add_assoc])

/-- Quotient bijection for periodic functions on `ZMod (p * d)`:
functions `f : ZMod (p * d) → Fin s` with `f (x + d) = f x` are in bijection with
`g : ZMod d → Fin s`, with fiber cardinalities scaling by `p`. -/
private lemma q19 {p d s : ℕ} [NeZero d] [NeZero (p * d)] (hp : 0 < p)
    (g : ZMod d → Fin s) (j : Fin s) :
    (Finset.univ.filter (fun x : ZMod (p * d) => g (ZMod.castHom (dvd_mul_left d p) (ZMod d) x) = j)).card =
      p * (Finset.univ.filter (fun y : ZMod d => g y = j)).card := by
  classical
  let φ : ZMod (p * d) →+* ZMod d := ZMod.castHom (dvd_mul_left d p) (ZMod d)
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ZMod (p * d) => g (φ x) = j),
      φ x ∈ Finset.univ.filter (fun y : ZMod d => g y = j) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ Finset.univ.filter (fun y : ZMod d => g y = j),
      ((Finset.univ.filter (fun x : ZMod (p * d) => g (φ x) = j)).filter (fun x => φ x = y)).card = p := by
    intro y hy
    have hgy : g y = j := (Finset.mem_filter.mp hy).2
    have hflt : (Finset.univ.filter (fun x : ZMod (p * d) => g (φ x) = j)).filter (fun x => φ x = y) =
        Finset.univ.filter (fun x : ZMod (p * d) => φ x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h, hgy], h⟩
    rw [hflt]
    -- Bijection between `Fin p` and `{x : ZMod (p * d) | φ x = y}` via `i ↦ (y.val + i * d : ZMod (p * d))`
    have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hcard : (Finset.univ.filter (fun x : ZMod (p * d) => φ x = y)).card = (Finset.univ : Finset (Fin p)).card := by
      symm
      apply Finset.card_bij (fun (i : Fin p) _ => ((y.val + i.1 * d : ℕ) : ZMod (p * d)))
      · intro i _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
        rw [map_natCast]
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]
      · intro i1 _ i2 _ heq
        have hlt1 : y.val + i1.1 * d < p * d := by
          have hy_lt : y.val < d := ZMod.val_lt y
          nlinarith [i1.2]
        have hlt2 : y.val + i2.1 * d < p * d := by
          have hy_lt : y.val < d := ZMod.val_lt y
          nlinarith [i2.2]
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        exact Fin.ext (by nlinarith)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hx
        have hxval : x.val % d = y.val := by
          have h1 : (x.val : ZMod d) = y := by
            have := congrArg φ (ZMod.natCast_zmod_val x)
            rw [map_natCast, hx] at this
            exact this
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast] at h2
          exact h2
        have hq_lt : x.val / d < p := by
          have hx_lt : x.val < p * d := ZMod.val_lt x
          have hcomm : p * d = d * p := mul_comm p d
          have hx_lt' : x.val < d * p := lt_of_lt_of_eq hx_lt hcomm
          exact Nat.div_lt_of_lt_mul hx_lt'
        refine ⟨⟨x.val / d, hq_lt⟩, Finset.mem_univ _, ?_⟩
        have hdecomp : y.val + x.val / d * d = x.val := by
          have := Nat.div_add_mod x.val d
          rw [hxval] at this
          linarith
        rw [hdecomp, ZMod.natCast_zmod_val]
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma q9 {p d : ℕ} [NeZero d] [NeZero (p * d)] {β : Type*}
    (f : ZMod (p * d) → β) (hper : ∀ x : ZMod (p * d), f (x + (d : ZMod (p * d))) = f x) :
    ∃ g : ZMod d → β, ∀ x : ZMod (p * d),
      f x = g (ZMod.castHom (dvd_mul_left d p) (ZMod d) x) := by
  let g : ZMod d → β := fun y => f (y.val : ZMod (p * d))
  refine ⟨g, fun x => ?_⟩
  have hshift : ∀ q : ℕ, ∀ r : ZMod (p * d), f (r + ((q * d : ℕ) : ZMod (p * d))) = f r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have : r + (((q + 1) * d : ℕ) : ZMod (p * d)) =
          (r + ((q * d : ℕ) : ZMod (p * d))) + (d : ZMod (p * d)) := by
        push_cast; ring
      rw [this, hper, ih]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let φ := ZMod.castHom (dvd_mul_left d p) (ZMod d)
  have hval : (φ x).val = x.val % d := by
    have h1 : (x.val : ZMod d) = φ x := by
      have := congrArg φ (ZMod.natCast_zmod_val x)
      rwa [map_natCast] at this
    rw [← h1, ZMod.val_natCast]
  change f x = f ((φ x).val : ZMod (p * d))
  rw [hval]
  have hx : x = ((x.val % d : ℕ) : ZMod (p * d)) + (((x.val / d) * d : ℕ) : ZMod (p * d)) := by
    rw [← Nat.cast_add]
    have := Nat.div_add_mod x.val d
    have hsum : x.val % d + x.val / d * d = x.val := by linarith
    rw [hsum, ZMod.natCast_zmod_val]
  conv_lhs => rw [hx]
  exact hshift (x.val / d) ((x.val % d : ℕ) : ZMod (p * d))

/-- Gauss congruence for `q33`: for any prime `p`, `r ≥ 1`, `k ≥ 1`, and `s`,
`(p ^ r : ℤ) ∣ (q33 (p ^ r * k) s : ℤ) - (q33 (p ^ (r - 1) * k) s : ℤ)`. -/
private lemma q12 {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) (s : ℕ) :
    (p ^ r : ℤ) ∣ (q33 (p ^ r * k) s : ℤ) - (q33 (p ^ (r - 1) * k) s : ℤ) := by
  classical
  have hne1 : NeZero (2 * (p ^ r * k)) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos hp.pos r) (by omega)))⟩
  have hne2 : NeZero (2 * (p ^ (r - 1) * k)) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos hp.pos (r - 1)) (by omega)))⟩
  have hM_eq : 2 * (p ^ r * k) = p * (2 * (p ^ (r - 1) * k)) := by
    have : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [this]; ring
  by_cases hp2 : p = 2
  · -- Case `p = 2`: `M = 2^(r+1) * k`, fixed points of `+ 2^r * k` are ALL surjections `ZMod (2^r * k) → Fin s`
    subst hp2
    have hM2 : 2 * (2 ^ r * k) = 2 ^ (r + 1) * k := by rw [pow_succ']; ring
    have hdvd1 := q7 (α := q24 (2 * (2 ^ r * k)) s)
      (M := 2 * (2 ^ r * k)) (p := 2) (e := r + 1) (t := k) hp (by omega) hk hM2
    dsimp only at hdvd1
    rw [Nat.add_sub_cancel] at hdvd1
    let h₀ : Multiplicative (ZMod (2 * (2 ^ r * k))) :=
      Multiplicative.ofAdd ((2 ^ r * k : ℕ) : ZMod (2 * (2 ^ r * k)))
    have hne_half : NeZero (2 ^ r * k) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos (pow_pos (by omega : 0 < 2) r) (by omega))⟩
    have hM_half : 2 * (2 ^ r * k) = 2 * (2 ^ r * k) := rfl
    -- Bijection between `{f : q24 (2 * (2^r * k)) s // h₀ • f = f}` and `{g : ZMod (2^r * k) → Fin s // Surjective g}`
    let SurjHalf := { g : ZMod (2 ^ r * k) → Fin s // Function.Surjective g }
    have hcard_fix :
        Fintype.card { f : q24 (2 * (2 ^ r * k)) s // h₀ • f = f } =
          Fintype.card SurjHalf := by
      let φ : ZMod (2 * (2 ^ r * k)) →+* ZMod (2 ^ r * k) :=
        ZMod.castHom (dvd_mul_left (2 ^ r * k) 2) (ZMod (2 ^ r * k))
      have hφ_surj : Function.Surjective φ := ZMod.castHom_surjective (dvd_mul_left (2 ^ r * k) 2)
      apply Fintype.card_congr
      refine {
        toFun := fun ⟨⟨f, hsurj, _⟩, hfix⟩ => by
          have hper : ∀ x : ZMod (2 * (2 ^ r * k)), f (x + ((2 ^ r * k : ℕ) : ZMod (2 * (2 ^ r * k)))) = f x :=
            fun x => congrFun (congrArg Subtype.val hfix) x
          let g : ZMod (2 ^ r * k) → Fin s := fun y => f (y.val : ZMod (2 * (2 ^ r * k)))
          have hg_eq : ∀ x, f x = g (φ x) := by
            obtain ⟨g', hg'⟩ := q9 (p := 2) (d := 2 ^ r * k) f hper
            intro x
            have hgg' : ∀ y : ZMod (2 ^ r * k), g y = g' y := fun y => by
              dsimp only [g]
              rw [hg']
              congr 1
              simp [φ]
            rw [hg' x, hgg']
          refine ⟨g, fun j => ?_⟩
          obtain ⟨x, hx⟩ := hsurj j
          exact ⟨φ x, by rw [← hg_eq x, hx]⟩
        invFun := fun ⟨g, hgsurj⟩ => by
          refine ⟨⟨fun x => g (φ x), hgsurj.comp hφ_surj, fun j => ?_⟩, ?_⟩
          · rw [q19 (p := 2) (d := 2 ^ r * k) (by omega) g j]
            exact even_two_mul _
          · apply Subtype.ext
            funext x
            change g (φ (x + ((2 ^ r * k : ℕ) : ZMod (2 * (2 ^ r * k))))) = g (φ x)
            rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
        left_inv := fun ⟨⟨f, hsurj, heven⟩, hfix⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          funext x
          have hper : ∀ y : ZMod (2 * (2 ^ r * k)), f (y + ((2 ^ r * k : ℕ) : ZMod (2 * (2 ^ r * k)))) = f y :=
            fun y => congrFun (congrArg Subtype.val hfix) y
          obtain ⟨g', hg'⟩ := q9 (p := 2) (d := 2 ^ r * k) f hper
          dsimp only
          rw [hg', hg' x]
          congr 1
          simp [φ]
        right_inv := fun ⟨g, _⟩ => by
          apply Subtype.ext
          funext y
          dsimp only
          congr 1
          simp [φ]
      }
    -- Split `SurjHalf` into `q24 (2^r * k) s` and `OddHalf`
    let OddHalf := { g : ZMod (2 ^ r * k) → Fin s //
      Function.Surjective g ∧ ¬ ∀ j : Fin s, Even (Finset.univ.filter (fun x => g x = j)).card }
    have hsplit_half :
        Fintype.card SurjHalf =
          Fintype.card (q24 (2 ^ r * k) s) + Fintype.card OddHalf := by
      have heq1 : q24 (2 ^ r * k) s ≃
          { g : SurjHalf // ∀ j : Fin s, Even (Finset.univ.filter (fun x => g.1 x = j)).card } :=
        { toFun := fun ⟨g, h1, h2⟩ => ⟨⟨g, h1⟩, h2⟩
          invFun := fun ⟨⟨g, h1⟩, h2⟩ => ⟨g, h1, h2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have heq2 : OddHalf ≃
          { g : SurjHalf // ¬ ∀ j : Fin s, Even (Finset.univ.filter (fun x => g.1 x = j)).card } :=
        { toFun := fun ⟨g, h1, h2⟩ => ⟨⟨g, h1⟩, h2⟩
          invFun := fun ⟨⟨g, h1⟩, h2⟩ => ⟨g, h1, h2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Fintype.card_congr heq1, Fintype.card_congr heq2]
      have h1 := Fintype.card_subtype_compl
        (p := fun g : SurjHalf => ∀ j : Fin s, Even (Finset.univ.filter (fun x => g.1 x = j)).card)
      have h2 := Fintype.card_subtype_le
        (p := fun g : SurjHalf => ∀ j : Fin s, Even (Finset.univ.filter (fun x => g.1 x = j)).card)
      omega
    -- Translation action of `Multiplicative (ZMod (2^r * k))` on `OddHalf` has NO fixed points of `+ (2^(r-1) * k)`!
    letI : MulAction (Multiplicative (ZMod (2 ^ r * k))) OddHalf := {
      smul := fun a g =>
        ⟨fun x => g.1 (x + Multiplicative.toAdd a),
         fun j => by
           obtain ⟨y, hy⟩ := g.2.1 j
           exact ⟨y - Multiplicative.toAdd a, by simpa using hy⟩,
         fun hall => g.2.2 fun j => by
           have hcard :
               (Finset.univ.filter (fun x : ZMod (2 ^ r * k) => g.1 (x + Multiplicative.toAdd a) = j)).card =
               (Finset.univ.filter (fun y : ZMod (2 ^ r * k) => g.1 y = j)).card := by
             apply Finset.card_bij (fun x _ => x + Multiplicative.toAdd a)
             · intro x hx; simpa using hx
             · intro x1 _ x2 _ h; exact add_right_cancel h
             · intro y hy; exact ⟨y - Multiplicative.toAdd a, by simpa using hy, sub_add_cancel _ _⟩
           rw [← hcard]
           exact hall j⟩
      one_smul := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by
        show g (x + Multiplicative.toAdd (1 : Multiplicative (ZMod (2 ^ r * k)))) = g x
        rw [toAdd_one, add_zero])
      mul_smul := fun a b ⟨g, _, _⟩ => Subtype.ext (funext fun x => by
        show g (x + Multiplicative.toAdd (a * b)) =
          g ((x + Multiplicative.toAdd a) + Multiplicative.toAdd b)
        rw [toAdd_mul, add_assoc])
    }
    have hdvd2 := q7 (α := OddHalf)
      (M := 2 ^ r * k) (p := 2) (e := r) (t := k) hp hr hk rfl
    dsimp only at hdvd2
    let h₁ : Multiplicative (ZMod (2 ^ r * k)) :=
      Multiplicative.ofAdd ((2 ^ (r - 1) * k : ℕ) : ZMod (2 ^ r * k))
    have hfix_empty : Fintype.card { g : OddHalf // h₁ • g = g } = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨⟨g, _, hnall⟩, hfix⟩ => hnall fun j => ?_⟩
      have hne_q : NeZero (2 ^ (r - 1) * k) :=
        ⟨Nat.ne_of_gt (Nat.mul_pos (pow_pos (by omega : 0 < 2) (r - 1)) (by omega))⟩
      have hmul2 : 2 ^ r * k = 2 * (2 ^ (r - 1) * k) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
      have hper : ∀ x : ZMod (2 ^ r * k), g (x + ((2 ^ (r - 1) * k : ℕ) : ZMod (2 ^ r * k))) = g x :=
        fun x => congrFun (congrArg Subtype.val hfix) x
      -- Transport across `hmul2`
      let eZ : ZMod (2 * (2 ^ (r - 1) * k)) ≃+* ZMod (2 ^ r * k) := ZMod.ringEquivCongr hmul2.symm
      let f' : ZMod (2 * (2 ^ (r - 1) * k)) → Fin s := fun x => g (eZ x)
      have hper' : ∀ x, f' (x + ((2 ^ (r - 1) * k : ℕ) : ZMod (2 * (2 ^ (r - 1) * k)))) = f' x := by
        intro x
        dsimp only [f']
        rw [map_add, map_natCast]
        exact hper (eZ x)
      obtain ⟨g', hg'⟩ := q9 (p := 2) (d := 2 ^ (r - 1) * k) f' hper'
      have hcard_eq :
          (Finset.univ.filter (fun x : ZMod (2 ^ r * k) => g x = j)).card =
          (Finset.univ.filter (fun x : ZMod (2 * (2 ^ (r - 1) * k)) =>
            g' (ZMod.castHom (dvd_mul_left (2 ^ (r - 1) * k) 2) (ZMod (2 ^ (r - 1) * k)) x) = j)).card := by
        symm
        apply Finset.card_bij (fun x _ => eZ x)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          change f' x = j
          rw [hg' x]; exact hx
        · intro x1 _ x2 _ h; exact eZ.injective h
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨eZ.symm y, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : f' (eZ.symm y) = j := by simpa [f'] using hy
          rwa [hg'] at this
      rw [hcard_eq, q19 (p := 2) (d := 2 ^ (r - 1) * k) (by omega) g' j]
      exact even_two_mul _
    rw [hfix_empty, Nat.sub_zero] at hdvd2
    have hcard_half_eq : Fintype.card (q24 (2 ^ r * k) s) = q33 (2 ^ (r - 1) * k) s := by
      have hmul2 : 2 ^ r * k = 2 * (2 ^ (r - 1) * k) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
      rw [← q20 (2 ^ (r - 1) * k) s]
      let eZ : ZMod (2 ^ r * k) ≃ ZMod (2 * (2 ^ (r - 1) * k)) :=
        (ZMod.ringEquivCongr hmul2).toEquiv
      apply Fintype.card_congr
      refine {
        toFun := fun ⟨g, h1, h2⟩ =>
          ⟨fun x => g (eZ.symm x), h1.comp eZ.symm.surjective, fun j => by
            have hcard :
                (Finset.univ.filter (fun x : ZMod (2 * (2 ^ (r - 1) * k)) => g (eZ.symm x) = j)).card =
                (Finset.univ.filter (fun y : ZMod (2 ^ r * k) => g y = j)).card := by
              apply Finset.card_bij (fun x _ => eZ.symm x)
              · intro x hx; simpa using hx
              · intro x1 _ x2 _ h; exact eZ.symm.injective h
              · intro y hy; exact ⟨eZ y, by simpa using hy, by simp⟩
            rw [hcard]; exact h2 j⟩
        invFun := fun ⟨g, h1, h2⟩ =>
          ⟨fun y => g (eZ y), h1.comp eZ.surjective, fun j => by
            have hcard :
                (Finset.univ.filter (fun y : ZMod (2 ^ r * k) => g (eZ y) = j)).card =
                (Finset.univ.filter (fun x : ZMod (2 * (2 ^ (r - 1) * k)) => g x = j)).card := by
              apply Finset.card_bij (fun y _ => eZ y)
              · intro y hy; simpa using hy
              · intro y1 _ y2 _ h; exact eZ.injective h
              · intro x hx; exact ⟨eZ.symm x, by simpa using hx, by simp⟩
            rw [hcard]; exact h2 j⟩
        left_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun y => by simp)
        right_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by simp)
      }
    -- Combine: `2^r ∣ q33 (2^r * k) s - card SurjHalf` and `card SurjHalf = q33 (2^(r-1) * k) s + card OddHalf`
    have hdvd1' : 2 ^ r ∣ Fintype.card (q24 (2 * (2 ^ r * k)) s) -
        Fintype.card { f : q24 (2 * (2 ^ r * k)) s // h₀ • f = f } :=
      dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hdvd1
    rw [q20, hcard_fix, hsplit_half, hcard_half_eq] at hdvd1'
    have hle1 : q33 (2 ^ (r - 1) * k) s + Fintype.card OddHalf ≤ q33 (2 ^ r * k) s := by
      rw [← hcard_half_eq, ← hsplit_half, ← hcard_fix, ← q20]
      exact Fintype.card_subtype_le _
    obtain ⟨q1, hq1⟩ := hdvd1'
    obtain ⟨q2, hq2⟩ := hdvd2
    refine ⟨(q1 + q2 : ℤ), ?_⟩
    push_cast
    zify [hle1] at hq1
    linarith
  · -- Case `p` odd: `M = p^r * (2 * k)`, fixed points of `+ (2 * p^(r-1) * k)` are in bijection with `q24 (2 * p^(r-1) * k) s`
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hM_odd : 2 * (p ^ r * k) = p ^ r * (2 * k) := by ring
    have hdvd := q7 (α := q24 (2 * (p ^ r * k)) s)
      (M := 2 * (p ^ r * k)) (p := p) (e := r) (t := 2 * k) hp hr (by omega) hM_odd
    dsimp only at hdvd
    let h₀ : Multiplicative (ZMod (2 * (p ^ r * k))) :=
      Multiplicative.ofAdd ((p ^ (r - 1) * (2 * k) : ℕ) : ZMod (2 * (p ^ r * k)))
    have hd_eq : p ^ (r - 1) * (2 * k) = 2 * (p ^ (r - 1) * k) := by ring
    have hcard_fix :
        Fintype.card { f : q24 (2 * (p ^ r * k)) s // h₀ • f = f } =
          Fintype.card (q24 (2 * (p ^ (r - 1) * k)) s) := by
      let d := 2 * (p ^ (r - 1) * k)
      haveI hne_pd : NeZero (p * d) := ⟨by dsimp only [d]; rw [← hM_eq]; exact hne1.out⟩
      let eZ : ZMod (2 * (p ^ r * k)) ≃+* ZMod (p * d) := ZMod.ringEquivCongr hM_eq
      let φ : ZMod (p * d) →+* ZMod d := ZMod.castHom (dvd_mul_left d p) (ZMod d)
      have hφ_surj : Function.Surjective φ := ZMod.castHom_surjective (dvd_mul_left d p)
      let ψ : ZMod (2 * (p ^ r * k)) →+* ZMod d := φ.comp eZ.toRingHom
      have hψ_surj : Function.Surjective ψ := hφ_surj.comp eZ.surjective
      have hfiber_ψ : ∀ (g : ZMod d → Fin s) (j : Fin s),
          (Finset.univ.filter (fun x : ZMod (2 * (p ^ r * k)) => g (ψ x) = j)).card =
          p * (Finset.univ.filter (fun y : ZMod d => g y = j)).card := by
        intro g j
        have h1 : (Finset.univ.filter (fun x : ZMod (2 * (p ^ r * k)) => g (ψ x) = j)).card =
            (Finset.univ.filter (fun z : ZMod (p * d) => g (φ z) = j)).card := by
          apply Finset.card_bij (fun x _ => eZ x)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx
          · intro x1 _ x2 _ h; exact eZ.injective h
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            refine ⟨eZ.symm z, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
            simpa using hz
        rw [h1, q19 (p := p) (d := d) hp.pos g j]
      apply Fintype.card_congr
      refine {
        toFun := fun ⟨⟨f, hsurj, heven⟩, hfix⟩ => by
          have hper : ∀ x : ZMod (2 * (p ^ r * k)), f (x + ((d : ℕ) : ZMod (2 * (p ^ r * k)))) = f x := by
            intro x
            have h1 : f (x + ((p ^ (r - 1) * (2 * k) : ℕ) : ZMod (2 * (p ^ r * k)))) = f x :=
              congrFun (congrArg Subtype.val hfix) x
            rwa [hd_eq] at h1
          let f' : ZMod (p * d) → Fin s := fun z => f (eZ.symm z)
          have hper' : ∀ z : ZMod (p * d), f' (z + ((d : ℕ) : ZMod (p * d))) = f' z := by
            intro z
            dsimp only [f']
            rw [map_add, map_natCast]
            exact hper (eZ.symm z)
          let g : ZMod d → Fin s := fun y => f (eZ.symm (y.val : ZMod (p * d)))
          have hg_eq : ∀ x, f x = g (ψ x) := by
            obtain ⟨g', hg'⟩ := q9 (p := p) (d := d) f' hper'
            intro x
            have hgg' : ∀ y : ZMod d, g y = g' y := fun y => by
              change f' (y.val : ZMod (p * d)) = g' y
              rw [hg']
              congr 1
              simp [φ]
            have h1 : f x = f' (eZ x) := by simp [f']
            rw [h1, hg', hgg']
            rfl
          refine ⟨g, fun j => ?_, fun j => ?_⟩
          · obtain ⟨x, hx⟩ := hsurj j
            exact ⟨ψ x, by rw [← hg_eq x, hx]⟩
          · have hcard : (Finset.univ.filter (fun x : ZMod (2 * (p ^ r * k)) => f x = j)).card =
                p * (Finset.univ.filter (fun y : ZMod d => g y = j)).card := by
              rw [← hfiber_ψ g j]
              congr 1
              ext x
              simp [hg_eq x]
            have hev := heven j
            rw [hcard, Nat.even_mul] at hev
            rcases hev with hp_ev | hg_ev
            · exact absurd hp_ev (Nat.not_even_iff_odd.mpr hp_odd)
            · exact hg_ev
        invFun := fun ⟨g, hgsurj, hgeven⟩ => by
          refine ⟨⟨fun x => g (ψ x), hgsurj.comp hψ_surj, fun j => ?_⟩, ?_⟩
          · rw [hfiber_ψ g j]
            exact Even.mul_left (hgeven j) p
          · apply Subtype.ext
            funext x
            change g (ψ (x + Multiplicative.toAdd h₀)) = g (ψ x)
            simp only [h₀, toAdd_ofAdd, hd_eq]
            rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
        left_inv := fun ⟨⟨f, hsurj, heven⟩, hfix⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          funext x
          have hper : ∀ y : ZMod (2 * (p ^ r * k)), f (y + ((d : ℕ) : ZMod (2 * (p ^ r * k)))) = f y := by
            intro y
            have h1 : f (y + ((p ^ (r - 1) * (2 * k) : ℕ) : ZMod (2 * (p ^ r * k)))) = f y :=
              congrFun (congrArg Subtype.val hfix) y
            rwa [hd_eq] at h1
          let f' : ZMod (p * d) → Fin s := fun z => f (eZ.symm z)
          have hper' : ∀ z : ZMod (p * d), f' (z + ((d : ℕ) : ZMod (p * d))) = f' z := by
            intro z; dsimp only [f']; rw [map_add, map_natCast]; exact hper (eZ.symm z)
          obtain ⟨g', hg'⟩ := q9 (p := p) (d := d) f' hper'
          dsimp only
          change f' ((ψ x).val : ZMod (p * d)) = f x
          rw [hg']
          have h1 : f x = f' (eZ x) := by simp [f']
          rw [h1, hg']
          congr 1
          simp [φ, ψ]
        right_inv := fun ⟨g, _, _⟩ => by
          apply Subtype.ext
          funext y
          dsimp only
          congr 1
          simp [ψ, φ]
      }
    have hle : q33 (p ^ (r - 1) * k) s ≤ q33 (p ^ r * k) s := by
      rw [← q20, ← q20, ← hcard_fix]
      exact Fintype.card_subtype_le _
    rw [q20, hcard_fix, q20] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    zify [hle] at hq
    linarith

private lemma q10 (m : ℤ) {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (p ^ r : ℤ) ∣ u255928 m (p ^ r * k) - u255928 m (p ^ (r - 1) * k) := by
  rw [q13, q13]
  have hle : p ^ (r - 1) * k ≤ p ^ r * k :=
    Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos (by omega))
  have hext :
      (∑ s ∈ Finset.range (p ^ (r - 1) * k + 1), m ^ s * (q33 (p ^ (r - 1) * k) s : ℤ)) =
      ∑ s ∈ Finset.range (p ^ r * k + 1), m ^ s * (q33 (p ^ (r - 1) * k) s : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hnot
    have hgt : p ^ (r - 1) * k < s := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [q17 hgt]
    simp
  rw [hext, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro s _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (q12 hp hr hk s) _

/-! ## Step 3: Möbius inversion and divisibility `d ∣ ∑_{e ∣ d} μ(d / e) * u(e)` -/

open scoped ArithmeticFunction.Moebius

private def q31 (m : ℤ) (d : ℕ) : ℤ :=
  ∑ e ∈ d.divisors, μ (d / e) * u255928 m e

private lemma q14 (m : ℤ) {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hcop : ¬ p ∣ k) :
    (p ^ r : ℤ) ∣ q31 m (p ^ r * k) := by
  unfold q31
  have hcop_nat : Nat.Coprime (p ^ r) k := (hp.coprime_iff_not_dvd.mpr hcop).pow_left r
  have hmul_div :
      (∑ e ∈ (p ^ r * k).divisors, μ ((p ^ r * k) / e) * u255928 m e) =
      ∑ x ∈ (p ^ r).divisors, ∑ b ∈ k.divisors,
        μ ((p ^ r * k) / (x * b)) * u255928 m (x * b) := by
    rw [← Finset.sum_product (f := fun ab : ℕ × ℕ => μ ((p ^ r * k) / (ab.1 * ab.2)) * u255928 m (ab.1 * ab.2))]
    symm
    apply Finset.sum_bij (fun ab _ => ab.1 * ab.2)
    · intro ab hab
      simp only [Finset.mem_product, Nat.mem_divisors] at hab ⊢
      exact ⟨mul_dvd_mul hab.1.1 hab.2.1, Nat.mul_ne_zero hab.1.2 hab.2.2⟩
    · intro ab1 hab1 ab2 hab2 heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hab1 hab2
      have hc1 : Nat.Coprime ab1.1 ab2.2 := hcop_nat.coprime_dvd_left hab1.1.1 |>.coprime_dvd_right hab2.2.1
      have hc2 : Nat.Coprime ab2.1 ab1.2 := hcop_nat.coprime_dvd_left hab2.1.1 |>.coprime_dvd_right hab1.2.1
      have h1 : ab1.1 = ab2.1 :=
        Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_right ⟨ab1.2, heq.symm⟩)
          (hc2.dvd_of_dvd_mul_right ⟨ab2.2, heq⟩)
      have h2 : ab1.2 = ab2.2 := by
        have hpos : 0 < ab1.1 := Nat.pos_of_dvd_of_pos hab1.1.1 (pow_pos hp.pos r)
        rw [h1] at heq
        exact Nat.eq_of_mul_eq_mul_left (by omega) heq
      exact Prod.ext h1 h2
    · intro e he
      have hed : e ∣ p ^ r * k := Nat.dvd_of_mem_divisors he
      refine ⟨(Nat.gcd e (p ^ r), Nat.gcd e k), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero r hp.ne_zero⟩,
          ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
      · rw [← Nat.Coprime.gcd_mul _ hcop_nat]
        exact Nat.gcd_eq_left hed
    · intro _ _; rfl
  rw [hmul_div, Nat.divisors_prime_pow hp, Finset.sum_map]
  -- For `i ∈ range (r + 1)`, only `i = r` and `i = r - 1` have nonzero `μ(p^(r - i))`!
  have hfactor : ∀ i ∈ Finset.range (r + 1),
      (∑ b ∈ k.divisors, μ ((p ^ r * k) / (p ^ i * b)) * u255928 m (p ^ i * b)) =
      μ (p ^ (r - i)) * ∑ b ∈ k.divisors, μ (k / b) * u255928 m (p ^ i * b) := by
    intro i hi
    have hile : i ≤ r := by simp only [Finset.mem_range] at hi; omega
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hbk : b ∣ k := Nat.dvd_of_mem_divisors hb
    have hbpos : 0 < b := Nat.pos_of_mem_divisors hb
    have hpi_dvd : p ^ i ∣ p ^ r := pow_dvd_pow p hile
    have hdiv : (p ^ r * k) / (p ^ i * b) = p ^ (r - i) * (k / b) := by
      have h1 : p ^ r = p ^ i * p ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hile]
      have h2 : k = b * (k / b) := (Nat.mul_div_cancel' hbk).symm
      calc
        (p ^ r * k) / (p ^ i * b)
            = ((p ^ i * b) * (p ^ (r - i) * (k / b))) / (p ^ i * b) := by
              congr 1; (conv_lhs => rw [h1, h2]); ring
        _ = p ^ (r - i) * (k / b) :=
              Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos i) hbpos)
    have hcop_kb : Nat.Coprime (p ^ (r - i)) (k / b) := by
      apply (hp.coprime_iff_not_dvd.mpr ?_).pow_left (r - i)
      intro hpdiv
      exact hcop (dvd_trans hpdiv (Nat.div_dvd_of_dvd hbk))
    rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_kb, mul_assoc]
  have hsum_eq :
      (∑ x ∈ Finset.range (r + 1),
        ∑ b ∈ k.divisors,
          μ ((p ^ r * k) / (p ^ x * b)) * u255928 m (p ^ x * b)) =
      ∑ x ∈ Finset.range (r + 1),
        μ (p ^ (r - x)) * ∑ b ∈ k.divisors, μ (k / b) * u255928 m (p ^ x * b) :=
    Finset.sum_congr rfl hfactor
  simp only [Function.Embedding.coeFn_mk]
  rw [hsum_eq]
  -- Peel `x = r` and `x = r - 1`; all `x < r - 1` have `r - x ≥ 2`, so `μ(p^(r-x)) = 0`!
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest :
      ∑ x ∈ Finset.range r',
        μ (p ^ (r' + 1 - x)) * ∑ b ∈ k.divisors, μ (k / b) * u255928 m (p ^ x * b) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxlt : x < r' := Finset.mem_range.mp hx
    have hne0 : r' + 1 - x ≠ 0 := by omega
    have hne1 : r' + 1 - x ≠ 1 := by omega
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hne0, if_neg hne1, zero_mul]
  rw [hrest, zero_add]
  simp only [Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, one_mul,
    show r' + 1 - r' = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hp]
  have hdiff :
      -(∑ b ∈ k.divisors, μ (k / b) * u255928 m (p ^ r' * b)) +
        ∑ b ∈ k.divisors, μ (k / b) * u255928 m (p ^ (r' + 1) * b) =
      ∑ b ∈ k.divisors, μ (k / b) * (u255928 m (p ^ (r' + 1) * b) - u255928 m (p ^ r' * b)) := by
    rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [show (-1 : ℤ) * _ = -_ by ring, hdiff]
  apply Finset.dvd_sum
  intro b hb
  have hbpos : 1 ≤ b := Nat.pos_of_mem_divisors hb
  exact dvd_mul_of_dvd_right (q10 m hp (by omega) hbpos) _

private lemma q27 (m : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) ∣ q31 m d := by
  have hprod : (d : ℤ) = ∏ q ∈ d.primeFactors, ((q ^ d.factorization q : ℕ) : ℤ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (show d ≠ 0 by omega)]
    push_cast
    rfl
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro q1 hq1 q2 hq2 hne
    have hp1 : q1.Prime := Nat.prime_of_mem_primeFactors hq1
    have hp2 : q2.Prime := Nat.prime_of_mem_primeFactors hq2
    have hcop_nat : Nat.Coprime (q1 ^ d.factorization q1) (q2 ^ d.factorization q2) :=
      ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
    change IsCoprime ((q1 ^ d.factorization q1 : ℕ) : ℤ) ((q2 ^ d.factorization q2 : ℕ) : ℤ)
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    let e := d.factorization q
    have he : 1 ≤ e := by
      have : q ∈ d.factorization.support := by rwa [Nat.support_factorization]
      have := Finsupp.mem_support_iff.mp this
      omega
    have hqe_dvd : q ^ e ∣ d := Nat.ordProj_dvd d q
    let k' := d / q ^ e
    have hd_eq' : d = q ^ e * k' := (Nat.mul_div_cancel' hqe_dvd).symm
    have hk'_pos : 1 ≤ k' :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hqe_dvd) (pow_pos hqp.pos e)
    have hq_ndvd : ¬ q ∣ k' := by
      intro hqk
      have hqe1 : q ^ (e + 1) ∣ d := by
        rw [hd_eq', pow_succ]; exact mul_dvd_mul_left (q ^ e) hqk
      have hle := (hqp.pow_dvd_iff_le_factorization (by omega : d ≠ 0)).mp hqe1
      omega
    change ((q ^ e : ℕ) : ℤ) ∣ q31 m d
    rw [hd_eq']
    simpa [Nat.cast_pow] using q14 m hqp he hk'_pos hq_ndvd

private def q30 (m : ℤ) (d : ℕ) : ℤ :=
  q31 m d / (d : ℤ)

private lemma q15 (m : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * q30 m d = u255928 m n := by
  have hmul : ∀ d ∈ n.divisors, (d : ℤ) * q30 m d = q31 m d := by
    intro d hd
    have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    unfold q30
    exact Int.mul_ediv_cancel' (q27 m d hdpos)
  rw [Finset.sum_congr rfl hmul]
  unfold q31
  have hswap :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, μ (d / e) * u255928 m e) =
      ∑ e ∈ n.divisors, u255928 m e * ∑ t ∈ (n / e).divisors, μ t := by
    rw [Finset.sum_sigma']
    let target := n.divisors.sigma fun e => (n / e).divisors
    have hbij :
        (∑ p ∈ n.divisors.sigma Nat.divisors, μ (p.1 / p.2) * u255928 m p.2) =
        ∑ q ∈ target, u255928 m q.1 * μ q.2 := by
      apply Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩)
      · intro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors, target] at hp ⊢
        have hed : e ∣ d := hp.2.1
        have hdn : d ∣ n := hp.1.1
        have hen : e ∣ n := dvd_trans hed hdn
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos hen (by omega)
        refine ⟨⟨hen, hp.1.2⟩, ?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hen) hepos)⟩
        obtain ⟨q, hq⟩ := hed
        obtain ⟨r, hr⟩ := hdn
        refine ⟨r, ?_⟩
        have hne : n / e = q * r := by
          have : e * (q * r) = n := by rw [hr, hq]; ring
          rw [← this, Nat.mul_div_cancel_left _ hepos]
        have hde : d / e = q := by rw [hq, Nat.mul_div_cancel_left _ hepos]
        rw [hne, hde]
      · intro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        have he : e1 = e2 := congrArg Sigma.fst heq
        have hq : d1 / e1 = d2 / e2 := by
          have := congrArg Sigma.snd heq; simpa using this
        subst he
        have hd : d1 = d2 := by
          rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, hq]
        subst hd
        rfl
      · intro ⟨e, t⟩ hq
        simp only [Finset.mem_sigma, Nat.mem_divisors, target] at hq
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos hq.1.1 (by omega)
        have hte_dvd : e * t ∣ n := by
          obtain ⟨q, hq'⟩ := hq.2.1
          have h1 : n = e * (n / e) := (Nat.mul_div_cancel' hq.1.1).symm
          rw [h1, hq']
          exact ⟨q, by ring⟩
        refine ⟨⟨e * t, e⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          exact ⟨⟨hte_dvd, by omega⟩, ⟨dvd_mul_right e t, by
            have htpos : 0 < t := Nat.pos_of_dvd_of_pos hq.2.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hq.1.1) hepos)
            exact Nat.mul_ne_zero (by omega) (by omega)⟩⟩
        · simp [Nat.mul_div_cancel_left t hepos]
      · intro ⟨d, e⟩ _; ring
    rw [hbij]
    dsimp only [target]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
  rw [hswap]
  have hsingle :
      (∑ e ∈ n.divisors, u255928 m e * ∑ t ∈ (n / e).divisors, μ t) =
      u255928 m n * ∑ t ∈ (n / n).divisors, μ t := by
    apply Finset.sum_eq_single n
    · intro e he hne
      have hed : e ∣ n := Nat.dvd_of_mem_divisors he
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      have hdiv_ne1 : n / e ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hed
        rw [h1, mul_one] at this
        exact hne this
      have hsum0 : ∑ t ∈ (n / e).divisors, μ t = 0 := by
        have := ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := n / e)
        rw [ArithmeticFunction.moebius_mul_coe_zeta] at this
        simpa [ArithmeticFunction.one_apply, hdiv_ne1] using this.symm
      rw [hsum0, mul_zero]
    · intro hnot
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnot
  rw [hsingle, Nat.div_self (by omega)]
  simp

/-! ## Step 4: Finite Euler product `E_N ∈ ℤ⟦X⟧` and matching with `expSeries255928 m` -/

private noncomputable def q32 (d : ℕ) : PowerSeries ℤ :=
  mk fun n => if d ∣ n then 1 else 0

private lemma q11 (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d : PowerSeries ℤ) * q32 d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [q32, coeff_mk, coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · rw [if_neg hn0]
    by_cases hle : d ≤ n
    · rw [if_pos hle]
      have hiff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one]; omega
        · rintro ⟨q, hq⟩
          cases q with
          | zero => simp at hq; omega
          | succ q =>
            refine ⟨q, ?_⟩
            rw [mul_add, mul_one] at hq; omega
      by_cases hdvd : d ∣ n
      · rw [if_pos hdvd, if_pos (hiff.mpr hdvd)]; ring
      · rw [if_neg hdvd, if_neg (fun h => hdvd (hiff.mp h))]; ring
    · rw [if_neg hle, sub_zero]
      have hndvd : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (by omega) h)
      simp [hndvd]

private noncomputable def q26 (d : ℕ) (c : ℤ) : PowerSeries ℤ :=
  if 0 ≤ c then (q32 d) ^ c.toNat else (1 - X ^ d) ^ (-c).toNat

private noncomputable def q25 (m : ℤ) (N : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)

private lemma q16 (d : ℕ) :
    constantCoeff (q32 d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [q32]

private lemma q8 (d : ℕ) (hd : 1 ≤ d) (c : ℤ) :
    constantCoeff (q26 d c) = 1 := by
  unfold q26
  split_ifs
  · rw [map_pow, q16, one_pow]
  · rw [map_pow, map_sub, map_one, map_pow, constantCoeff_X,
      zero_pow (by omega), sub_zero, one_pow]

private lemma q4 (m : ℤ) (N : ℕ) :
    constantCoeff (q25 m N) = 1 := by
  unfold q25
  rw [map_prod]
  apply Finset.prod_eq_one
  intro d hd
  exact q8 d (Finset.mem_Icc.mp hd).1 _

private noncomputable def q34 : PowerSeries ℤ →+* PowerSeries ℚ :=
  map (Int.castRingHom ℚ)

private lemma q5 (d : ℕ) (hd : 1 ≤ d) (c : ℤ) :
    X * derivative ℚ (q34 (q26 d c)) =
      (((d : ℤ) * c : ℤ) : ℚ) •
        (X ^ d * q34 (q32 d) * q34 (q26 d c)) := by
  have hinv : (1 - X ^ d : PowerSeries ℚ) * q34 (q32 d) = 1 := by
    have h := congrArg q34 (q11 d hd)
    simpa [q34] using h
  have hderiv_base : X * derivative ℚ (1 - X ^ d : PowerSeries ℚ) =
      -((d : ℚ) • X ^ d) := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, derivative_pow,
      derivative_X, mul_one]
    have hX : X * (X ^ (d - 1) : PowerSeries ℚ) = X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    calc
      X * -((d : PowerSeries ℚ) * X ^ (d - 1))
          = -((d : PowerSeries ℚ) * (X * X ^ (d - 1))) := by ring
      _ = -((d : PowerSeries ℚ) * X ^ d) := by rw [hX]
      _ = -((d : ℚ) • X ^ d) := by rw [Algebra.smul_def]; simp
  have hderiv_geom : X * derivative ℚ (q34 (q32 d)) =
      (d : ℚ) • (X ^ d * q34 (q32 d) * q34 (q32 d)) := by
    have h0 := congrArg (fun s => X * derivative ℚ s) hinv
    rw [Derivation.map_one_eq_zero, mul_zero, Derivation.leibniz] at h0
    have h1 := congrArg (fun s => q34 (q32 d) * s) h0
    simp only [mul_zero, mul_add] at h1
    have hterm1 :
        q34 (q32 d) * (X * (((1 : PowerSeries ℚ) - X ^ d) • derivative ℚ (q34 (q32 d)))) =
        X * derivative ℚ (q34 (q32 d)) := by
      simp only [smul_eq_mul]
      calc
        q34 (q32 d) * (X * (((1 : PowerSeries ℚ) - X ^ d) * derivative ℚ (q34 (q32 d))))
            = ((1 - X ^ d) * q34 (q32 d)) * (X * derivative ℚ (q34 (q32 d))) := by ring
        _ = X * derivative ℚ (q34 (q32 d)) := by rw [hinv, one_mul]
    have hterm2 :
        q34 (q32 d) * (X * (q34 (q32 d) • derivative ℚ ((1 : PowerSeries ℚ) - X ^ d))) =
        -((d : ℚ) • (X ^ d * q34 (q32 d) * q34 (q32 d))) := by
      simp only [smul_eq_mul]
      calc
        q34 (q32 d) * (X * (q34 (q32 d) * derivative ℚ (1 - X ^ d)))
            = (q34 (q32 d) * q34 (q32 d)) * (X * derivative ℚ (1 - X ^ d)) := by ring
        _ = (q34 (q32 d) * q34 (q32 d)) * -((d : ℚ) • X ^ d) := by rw [hderiv_base]
        _ = -((d : ℚ) • (X ^ d * q34 (q32 d) * q34 (q32 d))) := by
              rw [mul_neg, mul_smul_comm]; congr 2; ring
    rw [hterm1, hterm2] at h1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
  unfold q26
  split_ifs with hc
  · rw [map_pow, derivative_pow]
    cases hk_eq : c.toNat with
    | zero =>
      have hc0 : c = 0 := by omega
      simp [hc0]
    | succ k =>
      have hk_cast : ((k + 1 : ℕ) : ℚ) = (c : ℚ) := by
        have : ((k + 1 : ℕ) : ℤ) = c := by rw [← hk_eq]; exact Int.toNat_of_nonneg hc
        exact_mod_cast this
      have hpow : (q34 (q32 d)) ^ (k + 1) = q34 (q32 d) * (q34 (q32 d)) ^ k := pow_succ' _ _
      simp only [Nat.add_sub_cancel]
      calc
        X * (((k + 1 : ℕ) : PowerSeries ℚ) * (q34 (q32 d)) ^ k *
            derivative ℚ (q34 (q32 d)))
            = ((k + 1 : ℕ) : ℚ) • ((q34 (q32 d)) ^ k *
                (X * derivative ℚ (q34 (q32 d)))) := by
              rw [Algebra.smul_def]; simp only [map_natCast]; ring
        _ = ((k + 1 : ℕ) : ℚ) • ((q34 (q32 d)) ^ k *
              ((d : ℚ) • (X ^ d * q34 (q32 d) * q34 (q32 d)))) := by
              rw [hderiv_geom]
        _ = (((d : ℤ) * c : ℤ) : ℚ) • (X ^ d * q34 (q32 d) * (q34 (q32 d)) ^ (k + 1)) := by
              rw [mul_smul_comm, smul_smul, hk_cast]
              push_cast
              rw [mul_comm (c : ℚ) (d : ℚ)]
              congr 1
              rw [hpow]; ring
  · have htoQ_base : q34 (1 - X ^ d) = (1 - X ^ d : PowerSeries ℚ) := by
      simp [q34]
    rw [map_pow, htoQ_base, derivative_pow]
    cases hk_eq : (-c).toNat with
    | zero => omega
    | succ k =>
      have hk_cast : ((k + 1 : ℕ) : ℚ) = -(c : ℚ) := by
        have : ((k + 1 : ℕ) : ℤ) = -c := by rw [← hk_eq]; exact Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hpow : (1 - X ^ d : PowerSeries ℚ) ^ (k + 1) =
          (1 - X ^ d) * (1 - X ^ d) ^ k := pow_succ' _ _
      simp only [Nat.add_sub_cancel]
      calc
        X * (((k + 1 : ℕ) : PowerSeries ℚ) * (1 - X ^ d) ^ k *
            derivative ℚ (1 - X ^ d))
            = ((k + 1 : ℕ) : ℚ) • ((1 - X ^ d) ^ k *
                (X * derivative ℚ (1 - X ^ d))) := by
              rw [Algebra.smul_def]; simp only [map_natCast]; ring
        _ = ((k + 1 : ℕ) : ℚ) • ((1 - X ^ d) ^ k * -((d : ℚ) • X ^ d)) := by
              rw [hderiv_base]
        _ = -(((k + 1 : ℕ) : ℚ) * (d : ℚ)) • (X ^ d * (1 - X ^ d) ^ k) := by
              rw [mul_neg, mul_smul_comm, smul_neg, smul_smul, neg_smul]; congr 2; ring
        _ = (((d : ℤ) * c : ℤ) : ℚ) • (X ^ d * q34 (q32 d) * (1 - X ^ d) ^ (k + 1)) := by
              rw [hk_cast]
              push_cast
              have hcoef : -(-(c : ℚ) * (d : ℚ)) = (d : ℚ) * (c : ℚ) := by ring
              rw [hcoef]
              congr 1
              calc
                X ^ d * (1 - X ^ d) ^ k
                    = X ^ d * ((1 - X ^ d) * q34 (q32 d)) * (1 - X ^ d) ^ k := by
                      rw [hinv, mul_one]
                _ = X ^ d * q34 (q32 d) * ((1 - X ^ d) * (1 - X ^ d) ^ k) := by ring
                _ = X ^ d * q34 (q32 d) * (1 - X ^ d) ^ (k + 1) := by rw [← hpow]

private lemma q3 (m : ℤ) (N : ℕ) :
    X * derivative ℚ (q34 (q25 m N)) =
      (∑ d ∈ Finset.Icc 1 N,
        (((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) *
        q34 (q25 m N) := by
  unfold q25
  induction N with
  | zero => simp [q34]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.prod_insert hnot, map_mul, Derivation.leibniz, mul_add]
    simp only [smul_eq_mul]
    rw [Finset.sum_insert hnot, add_mul]
    have h1 :
        X * (q34 (q26 (N + 1) (q30 m (N + 1))) *
          derivative ℚ (q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)))) =
        (∑ d ∈ Finset.Icc 1 N,
          (((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) *
          (q34 (q26 (N + 1) (q30 m (N + 1))) *
            q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d))) := by
      calc
        X * (q34 (q26 (N + 1) (q30 m (N + 1))) *
            derivative ℚ (q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d))))
            = q34 (q26 (N + 1) (q30 m (N + 1))) *
                (X * derivative ℚ
                  (q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)))) := by ring
        _ = q34 (q26 (N + 1) (q30 m (N + 1))) *
              ((∑ d ∈ Finset.Icc 1 N,
                (((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) *
                q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d))) := by rw [ih]
        _ = _ := by ring
    have h2 :
        X * (q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)) *
          derivative ℚ (q34 (q26 (N + 1) (q30 m (N + 1))))) =
        ((((N + 1 : ℕ) : ℤ) * q30 m (N + 1) : ℤ) : ℚ) •
          (X ^ (N + 1) * q34 (q32 (N + 1))) *
          (q34 (q26 (N + 1) (q30 m (N + 1))) *
            q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d))) := by
      calc
        X * (q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)) *
            derivative ℚ (q34 (q26 (N + 1) (q30 m (N + 1)))))
            = q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)) *
                (X * derivative ℚ
                  (q34 (q26 (N + 1) (q30 m (N + 1))))) := by ring
        _ = q34 (∏ d ∈ Finset.Icc 1 N, q26 d (q30 m d)) *
              (((((N + 1 : ℕ) : ℤ) * q30 m (N + 1) : ℤ) : ℚ) •
                (X ^ (N + 1) * q34 (q32 (N + 1)) *
                  q34 (q26 (N + 1) (q30 m (N + 1))))) := by
              rw [q5 (N + 1) (by omega)]
        _ = _ := by
              rw [mul_smul_comm, smul_mul_assoc]
              congr 1; ring
    rw [h1, h2, add_comm]

private lemma q6 (m : ℤ) :
    X * derivative ℚ (expSeries255928 m) =
      (mk fun n => if n = 0 then 0 else (u255928 m n : ℚ)) * expSeries255928 m := by
  unfold expSeries255928
  have hconst0 : constantCoeff (logSeries255928 m) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logSeries255928]
  have hsubst : HasSubst (logSeries255928 m) :=
    HasSubst.of_constantCoeff_zero' hconst0
  rw [derivative_subst hsubst, derivative_exp]
  have hXdlog :
      X * derivative ℚ (logSeries255928 m) =
        mk fun n => if n = 0 then 0 else (u255928 m n : ℚ) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [logSeries255928, coeff_mk, show n + 1 ≠ 0 by omega, ↓reduceIte]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hne ⊢
      field_simp [hne]
  calc
    X * ((exp ℚ).subst (logSeries255928 m) *
        derivative ℚ (logSeries255928 m))
        = (X * derivative ℚ (logSeries255928 m)) *
            (exp ℚ).subst (logSeries255928 m) := by ring
    _ = (mk fun n => if n = 0 then 0 else (u255928 m n : ℚ)) *
          (exp ℚ).subst (logSeries255928 m) := by rw [hXdlog]

private lemma q0 (m : ℤ) (N : ℕ) :
    ∀ n ≤ N, coeff n (expSeries255928 m) =
      coeff n (q34 (q25 m N)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
      have h1 : constantCoeff (expSeries255928 m) = 1 := by
        unfold expSeries255928
        have hconst0 : constantCoeff (logSeries255928 m) = 0 := by
          rw [← coeff_zero_eq_constantCoeff_apply]
          simp [logSeries255928]
        rw [← coeff_zero_eq_constantCoeff_apply,
          coeff_subst' (HasSubst.of_constantCoeff_zero' hconst0)]
        rw [finsum_eq_single _ 0]
        · simp
        · intro d hd
          rw [coeff_zero_eq_constantCoeff_apply, map_pow, hconst0, zero_pow hd, smul_zero]
      have h2 : constantCoeff (q34 (q25 m N)) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, q34, coeff_map,
          coeff_zero_eq_constantCoeff_apply, q4, map_one]
      rw [h1, h2]
    | succ n =>
      -- Compare `coeff (n + 1)` of `X * derivative` on both sides!
      have hL := congrArg (coeff (n + 1)) (q6 m)
      have hR := congrArg (coeff (n + 1)) (q3 m N)
      rw [coeff_succ_X_mul, coeff_derivative] at hL hR
      have hrhs_eq :
          coeff (n + 1)
            ((mk fun k => if k = 0 then 0 else (u255928 m k : ℚ)) * expSeries255928 m) =
          coeff (n + 1)
            ((∑ d ∈ Finset.Icc 1 N,
              (((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) *
              q34 (q25 m N)) := by
        rw [coeff_mul, coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (mk fun k => if k = 0 then 0 else (u255928 m k : ℚ)) *
              coeff j (expSeries255928 m)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (∑ d ∈ Finset.Icc 1 N,
              (((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) *
              coeff j (q34 (q25 m N)))]
        apply Finset.sum_congr rfl
        intro i hi
        have hile : i ≤ n + 1 := by simp only [Finset.mem_range] at hi; omega
        cases i with
        | zero =>
          simp only [coeff_mk, ↓reduceIte, zero_mul, map_sum]
          have h0 :
              ∑ d ∈ Finset.Icc 1 N,
                coeff 0
                  ((((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) = 0 := by
            apply Finset.sum_eq_zero
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [map_smul, smul_eq_mul, coeff_X_pow_mul']
            have hnot : ¬ d ≤ 0 := by omega
            simp [hnot]
          rw [h0, zero_mul]
        | succ i =>
          have hlt : n + 1 - (i + 1) < n + 1 := by omega
          rw [ih (n + 1 - (i + 1)) hlt (by omega)]
          congr 1
          simp only [coeff_mk, show i + 1 ≠ 0 by omega, ↓reduceIte, map_sum]
          have hcoeff_log :
              (∑ d ∈ Finset.Icc 1 N,
                coeff (i + 1)
                  ((((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d)))) =
              ∑ d ∈ (i + 1).divisors, (((d : ℤ) * q30 m d : ℤ) : ℚ) := by
            have hterm : ∀ d ∈ Finset.Icc 1 N,
                coeff (i + 1)
                  ((((d : ℤ) * q30 m d : ℤ) : ℚ) • (X ^ d * q34 (q32 d))) =
                if d ∣ i + 1 then (((d : ℤ) * q30 m d : ℤ) : ℚ) else 0 := by
              intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              rw [map_smul, smul_eq_mul, coeff_X_pow_mul']
              by_cases hle : d ≤ i + 1
              · rw [if_pos hle]
                simp only [q34, coeff_map, q32, coeff_mk]
                have hiff : d ∣ i + 1 - d ↔ d ∣ i + 1 := by
                  constructor
                  · rintro ⟨q, hq⟩
                    refine ⟨q + 1, ?_⟩
                    rw [mul_add, mul_one]; omega
                  · rintro ⟨q, hq⟩
                    cases q with
                    | zero => simp at hq
                    | succ q =>
                      refine ⟨q, ?_⟩
                      rw [mul_add, mul_one] at hq; omega
                by_cases hdvd : d ∣ i + 1
                · rw [if_pos (hiff.mpr hdvd), if_pos hdvd]; simp
                · rw [if_neg (fun h => hdvd (hiff.mp h)), if_neg hdvd]; simp
              · rw [if_neg hle, mul_zero]
                have hndvd : ¬ d ∣ i + 1 := fun h => hle (Nat.le_of_dvd (by omega) h)
                rw [if_neg hndvd]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
            apply Finset.sum_congr
            · ext d
              simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
              constructor
              · intro ⟨⟨_, _⟩, hdvd⟩
                exact ⟨hdvd, by omega⟩
              · intro ⟨hdvd, _⟩
                have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
                have hdle : d ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd
                exact ⟨⟨hd1, by omega⟩, hdvd⟩
            · intro d _; rfl
          rw [hcoeff_log]
          have hsum := q15 m (i + 1) (by omega)
          have hcast := congrArg (Int.cast (R := ℚ)) hsum
          simpa using hcast.symm
      have heq_mul : coeff (n + 1) (expSeries255928 m) * ((n : ℚ) + 1) =
          coeff (n + 1) (q34 (q25 m N)) * ((n : ℚ) + 1) := by
        rw [hL, hrhs_eq, ← hR]
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne heq_mul

private lemma main_proof :
    ∀ (m : ℤ) (n : ℕ), ∃ z : ℤ, coeff n (expSeries255928 m) = (z : ℚ) := by
  intro m n
  refine ⟨coeff n (q25 m n), ?_⟩
  rw [q0 m n n le_rfl]
  simp [q34]

end OMA.P_oeis_a255928

open OMA.S_oeis_a255928 OMA.P_oeis_a255928 in
theorem OMA.solution : type_of% @OMA.S_oeis_a255928.main :=
  main_proof
