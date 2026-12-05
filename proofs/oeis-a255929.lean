import OMAStatements.S_oeis_a255929

namespace OMA.P_oeis_a255929

open OMA.S_oeis_a255929
open PowerSeries Finset

/-! ## Step 1: Combinatorial interpretation `u255929 m n = ∑_{s=0}^n m^s * Teven n s` -/

/-- Surjective functions `Fin (2 * n) → Fin s` whose fibers all have even cardinality. -/
private def EvenSurj (n s : ℕ) : Type :=
  { f : Fin (2 * n) → Fin s //
    Function.Surjective f ∧ ∀ j : Fin s, Even (univ.filter (fun x => f x = j)).card }

private noncomputable instance (n s : ℕ) : Fintype (EvenSurj n s) := by
  unfold EvenSurj; infer_instance

private noncomputable def Teven (n s : ℕ) : ℕ :=
  Fintype.card (EvenSurj n s)

private lemma Teven_zero_zero : Teven 0 0 = 1 := by
  unfold Teven EvenSurj
  have huniq : Unique { f : Fin 0 → Fin 0 //
      Function.Surjective f ∧ ∀ j : Fin 0, Even (univ.filter (fun x => f x = j)).card } :=
    { default := ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => Fin.elim0 x) }
  exact Fintype.card_unique

private lemma Teven_zero_succ (s : ℕ) : Teven 0 (s + 1) = 0 := by
  unfold Teven
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hsurj, _⟩ => ?_⟩
  obtain ⟨x, _⟩ := hsurj 0
  exact Fin.elim0 x

private lemma Teven_succ_zero (n : ℕ) : Teven (n + 1) 0 = 0 := by
  unfold Teven
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, _, _⟩ => Fin.elim0 (f ⟨0, by omega⟩)⟩

private lemma Teven_eq_zero_of_lt {n s : ℕ} (h : n < s) : Teven n s = 0 := by
  unfold Teven
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hsurj, heven⟩ => ?_⟩
  have hsum : ∑ j : Fin s, (univ.filter (fun x => f x = j)).card = 2 * n := by
    have hcard := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun x _ => mem_univ (f x))
    simpa [Fintype.card_fin] using hcard.symm
  have hge2 : ∀ j : Fin s, 2 ≤ (univ.filter (fun x => f x = j)).card := by
    intro j
    obtain ⟨x, hx⟩ := hsurj j
    have hpos : 0 < (univ.filter (fun x => f x = j)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    obtain ⟨t, ht⟩ := heven j
    omega
  have hlb : 2 * s ≤ ∑ j : Fin s, (univ.filter (fun x => f x = j)).card := by
    calc
      2 * s = ∑ _j : Fin s, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin s, (univ.filter (fun x => f x = j)).card :=
            sum_le_sum fun j _ => hge2 j
  omega

/-- For a fixed subset `A ⊆ Fin (2*n)` of size `2*k < 2*n`, the fiber of `EvenSurj n (s+1)`
consisting of functions whose non-zero support is `A` is in bijection with `EvenSurj k s`. -/
private noncomputable def evenSurjFiberEquiv {n k s : ℕ} (hk : k < n)
    (A : Finset (Fin (2 * n))) (hA : A.card = 2 * k) :
    { f : EvenSurj n (s + 1) // univ.filter (fun x => f.1 x ≠ 0) = A } ≃ EvenSurj k s := by
  classical
  let e : Fin (2 * k) ≃o A := A.orderIsoOfFin hA
  refine {
    toFun := fun ⟨⟨f, hsurj, heven⟩, hsupp⟩ => by
      let g : Fin (2 * k) → Fin s := fun i =>
        (f (e i).1).pred (by
          have hmem : (e i).1 ∈ univ.filter (fun x => f x ≠ 0) := hsupp.symm ▸ (e i).2
          exact (mem_filter.mp hmem).2)
      have hgsurj : Function.Surjective g := by
        intro j
        obtain ⟨x, hx⟩ := hsurj j.succ
        have hxA : x ∈ A := by
          rw [← hsupp]
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change f x ≠ 0
          rw [hx]
          exact Fin.succ_ne_zero j
        refine ⟨e.symm ⟨x, hxA⟩, ?_⟩
        simp [g, hx]
      have hgeven : ∀ j : Fin s, Even (univ.filter (fun i => g i = j)).card := by
        intro j
        have hcard_eq : (univ.filter (fun i : Fin (2 * k) => g i = j)).card =
            (univ.filter (fun x : Fin (2 * n) => f x = j.succ)).card := by
          apply card_bij (fun i _ => (e i).1)
          · intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            have hmem : (e i).1 ∈ univ.filter (fun x => f x ≠ 0) := hsupp.symm ▸ (e i).2
            have hne : f (e i).1 ≠ 0 := (mem_filter.mp hmem).2
            have : (f (e i).1).pred hne = j := hi
            rw [← Fin.succ_pred (f (e i).1) hne, this]
          · intro i1 _ i2 _ heq
            exact e.injective (Subtype.ext heq)
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx
            have hxA : x ∈ A := by
              rw [← hsupp]
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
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
      have hsupp : univ.filter (fun x => f x ≠ 0) = A := by
        ext x
        simp only [mem_filter, mem_univ, true_and, f]
        split_ifs with hx
        · simp [hx, Fin.succ_ne_zero]
        · simp [hx]
      have hfsurj : Function.Surjective f := by
        intro j
        refine Fin.cases ?_ ?_ j
        · have hlt : A.card < (univ : Finset (Fin (2 * n))).card := by
            rw [hA, card_univ, Fintype.card_fin]; omega
          obtain ⟨x, _, hxA⟩ := exists_mem_notMem_of_card_lt_card hlt
          exact ⟨x, by simp [f, hxA]⟩
        · intro j'
          obtain ⟨i, hi⟩ := hgsurj j'
          refine ⟨(e i).1, ?_⟩
          simp [f, (e i).2, hi]
      have hfeven : ∀ j : Fin (s + 1), Even (univ.filter (fun x => f x = j)).card := by
        intro j
        refine Fin.cases ?_ ?_ j
        · have hflt : univ.filter (fun x : Fin (2 * n) => f x = 0) = Aᶜ := by
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_compl, f]
            split_ifs with hx
            · simp [Fin.succ_ne_zero, hx]
            · simp [hx]
          rw [hflt, card_compl, Fintype.card_fin, hA]
          exact ⟨n - k, by omega⟩
        · intro j'
          have hcard_eq : (univ.filter (fun x : Fin (2 * n) => f x = j'.succ)).card =
              (univ.filter (fun i : Fin (2 * k) => g i = j')).card := by
            symm
            apply card_bij (fun i _ => (e i).1)
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              simp [f, (e i).2, hi]
            · intro i1 _ i2 _ heq
              exact e.injective (Subtype.ext heq)
            · intro x hx
              simp only [mem_filter, mem_univ, true_and, f] at hx
              by_cases hxA : x ∈ A
              · rw [dif_pos hxA] at hx
                refine ⟨e.symm ⟨x, hxA⟩, ?_, by simp⟩
                simp only [mem_filter, mem_univ, true_and]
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
      · have hmem : x ∈ univ.filter (fun y => f y ≠ 0) := hsupp.symm ▸ hx
        have hne : f x ≠ 0 := (mem_filter.mp hmem).2
        simp only [OrderIso.apply_symm_apply, Fin.succ_pred]
      · have hnot : x ∉ univ.filter (fun y => f y ≠ 0) := hsupp.symm ▸ hx
        simp only [mem_filter, mem_univ, true_and, not_not] at hnot
        exact hnot.symm
    right_inv := fun ⟨g, hgsurj, hgeven⟩ => by
      apply Subtype.ext
      funext i
      dsimp only
      apply Fin.succ_injective
      rw [Fin.succ_pred, dif_pos (e i).2]
      simp
  }

private lemma Teven_rec (n s : ℕ) :
    Teven n (s + 1) = ∑ k ∈ range n, Nat.choose (2 * n) (2 * k) * Teven k s := by
  classical
  unfold Teven
  let supp : EvenSurj n (s + 1) → Finset (Fin (2 * n)) :=
    fun f => univ.filter (fun x => f.1 x ≠ 0)
  let validSets : Finset (Finset (Fin (2 * n))) :=
    (range n).biUnion fun k => (univ : Finset (Fin (2 * n))).powersetCard (2 * k)
  have hmaps : ∀ f ∈ (univ : Finset (EvenSurj n (s + 1))), supp f ∈ validSets := by
    intro ⟨f, hsurj, heven⟩ _
    have hcomp : (supp ⟨f, hsurj, heven⟩).card +
        (univ.filter (fun x : Fin (2 * n) => f x = 0)).card = 2 * n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n))))
        (p := fun x => f x = 0)
      simp only [card_univ, Fintype.card_fin] at this
      linarith
    have h0pos : 0 < (univ.filter (fun x : Fin (2 * n) => f x = 0)).card := by
      obtain ⟨x, hx⟩ := hsurj 0
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    obtain ⟨t0, ht0⟩ := heven 0
    simp only [validSets, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ, true_and]
    exact ⟨(supp ⟨f, hsurj, heven⟩).card / 2, by omega, by omega⟩
  rw [← card_univ, card_eq_sum_card_fiberwise hmaps]
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro k hk
    have hklt : k < n := mem_range.mp hk
    have hconst : ∀ A ∈ (univ : Finset (Fin (2 * n))).powersetCard (2 * k),
        (univ.filter (fun f : EvenSurj n (s + 1) => supp f = A)).card =
          Fintype.card (EvenSurj k s) := by
      intro A hA
      have hAcard : A.card = 2 * k := (mem_powersetCard.mp hA).2
      rw [← Fintype.card_coe]
      have heq1 : { f : EvenSurj n (s + 1) // f ∈ univ.filter (fun f => supp f = A) } ≃
          { f : EvenSurj n (s + 1) // supp f = A } :=
        Equiv.subtypeEquivRight fun f => by simp
      exact Fintype.card_congr (heq1.trans (evenSurjFiberEquiv hklt A hAcard))
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, card_powersetCard,
      card_univ, Fintype.card_fin]
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro A hA1 hA2
    have h1 := (mem_powersetCard.mp hA1).2
    have h2 := (mem_powersetCard.mp hA2).2
    omega

private lemma u255929_eq_sum_Teven (m : ℤ) (n : ℕ) :
    u255929 m n = ∑ s ∈ range (n + 1), m ^ s * (Teven n s : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [u255929, Teven_zero_zero]
    | succ n =>
      rw [u255929, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * u255929 m k)]
      have hih :
          (∑ k ∈ range (n + 1),
            (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * u255929 m k) =
          ∑ k ∈ range (n + 1),
            (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) *
              ∑ s ∈ range (n + 1), m ^ s * (Teven k s : ℤ) := by
        apply sum_congr rfl
        intro k hk
        have hklt : k < n + 1 := mem_range.mp hk
        rw [ih k hklt]
        congr 1
        apply sum_subset (range_mono (by omega))
        intro s _ hnot
        have hlt : k < s := by simp only [mem_range, not_lt] at hnot; omega
        rw [Teven_eq_zero_of_lt hlt]
        simp
      rw [hih]
      simp_rw [mul_sum]
      rw [sum_comm]
      rw [sum_range_succ' (fun s => m ^ s * (Teven (n + 1) s : ℤ)) (n + 1)]
      rw [Teven_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply sum_congr rfl
      intro s _
      rw [Teven_rec (n + 1) s, Nat.cast_sum, pow_succ', mul_assoc, mul_sum, mul_sum]
      apply sum_congr rfl
      intro k _
      push_cast
      ring

/-! ## Step 2: Cyclic group action lemma on `ZMod M` and Gauss congruence for `Teven` -/

/-- For any finite type `α` with a `MulAction` of `Multiplicative (ZMod M)` where `M = p ^ e * t`
(`p` prime, `e ≥ 1`, `t ≥ 1`), let `h₀ : ZMod M := (p ^ (e - 1) * t : ℕ)`.
Then `p ^ e` divides `Fintype.card α - Fintype.card {x : α // Multiplicative.ofAdd h₀ • x = x}`. -/
private lemma zmod_action_prime_pow_dvd {M p e t : ℕ} [NeZero M] (hp : p.Prime)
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
  apply dvd_sum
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
private def EvenSurjZMod (N s : ℕ) [NeZero N] : Type :=
  { f : ZMod N → Fin s //
    Function.Surjective f ∧ ∀ j : Fin s, Even (univ.filter (fun x => f x = j)).card }

private noncomputable instance (N s : ℕ) [NeZero N] : Fintype (EvenSurjZMod N s) := by
  unfold EvenSurjZMod; infer_instance

private lemma card_filter_equiv {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ≃ β) (f : β → γ) (j : γ) :
    (univ.filter (fun a => f (e a) = j)).card =
      (univ.filter (fun b => f b = j)).card := by
  apply card_bij (fun a _ => e a)
  · intro a ha; simpa using ha
  · intro a1 _ a2 _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

private lemma card_filter_add {G γ : Type*} [AddGroup G] [Fintype G] [DecidableEq γ]
    (t : G) (f : G → γ) (j : γ) :
    (univ.filter (fun x => f (x + t) = j)).card =
      (univ.filter (fun y => f y = j)).card := by
  apply card_bij (fun x _ => x + t)
  · intro x hx; simpa using hx
  · intro x1 _ x2 _ h; exact add_right_cancel h
  · intro y hy; exact ⟨y - t, by simpa using hy, sub_add_cancel _ _⟩


private lemma card_EvenSurjZMod (n s : ℕ) [NeZero (2 * n)] :
    Fintype.card (EvenSurjZMod (2 * n) s) = Teven n s := by
  classical
  unfold Teven
  let e : ZMod (2 * n) ≃ Fin (2 * n) := (ZMod.finEquiv (2 * n)).symm.toEquiv
  apply Fintype.card_congr
  refine {
    toFun := fun ⟨f, hsurj, heven⟩ =>
      ⟨fun x => f (e.symm x), hsurj.comp e.symm.surjective, fun j => by
        rw [card_filter_equiv e.symm f j]; exact heven j⟩
    invFun := fun ⟨g, hsurj, heven⟩ =>
      ⟨fun y => g (e y), hsurj.comp e.surjective, fun j => by
        rw [card_filter_equiv e g j]; exact heven j⟩
    left_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun y => by simp)
    right_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by simp)
  }

/-- Translation action of `Multiplicative (ZMod N)` on `EvenSurjZMod N s`. -/
private instance (N s : ℕ) [NeZero N] : MulAction (Multiplicative (ZMod N)) (EvenSurjZMod N s) where
  smul a f :=
    ⟨fun x => f.1 (x + Multiplicative.toAdd a),
     fun j => by
       obtain ⟨y, hy⟩ := f.2.1 j
       exact ⟨y - Multiplicative.toAdd a, by simpa using hy⟩,
     fun j => by
       rw [card_filter_add (Multiplicative.toAdd a) f.1 j]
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
private lemma fiber_card_castHom {p d s : ℕ} [NeZero d] [NeZero (p * d)] (hp : 0 < p)
    (g : ZMod d → Fin s) (j : Fin s) :
    (univ.filter (fun x : ZMod (p * d) => g (ZMod.castHom (dvd_mul_left d p) (ZMod d) x) = j)).card =
      p * (univ.filter (fun y : ZMod d => g y = j)).card := by
  classical
  let φ : ZMod (p * d) →+* ZMod d := ZMod.castHom (dvd_mul_left d p) (ZMod d)
  have hmaps : ∀ x ∈ univ.filter (fun x : ZMod (p * d) => g (φ x) = j),
      φ x ∈ univ.filter (fun y : ZMod d => g y = j) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ univ.filter (fun y : ZMod d => g y = j),
      ((univ.filter (fun x : ZMod (p * d) => g (φ x) = j)).filter (fun x => φ x = y)).card = p := by
    intro y hy
    have hgy : g y = j := (mem_filter.mp hy).2
    have hflt : (univ.filter (fun x : ZMod (p * d) => g (φ x) = j)).filter (fun x => φ x = y) =
        univ.filter (fun x : ZMod (p * d) => φ x = y) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h, hgy], h⟩
    rw [hflt]
    -- Bijection between `Fin p` and `{x : ZMod (p * d) | φ x = y}` via `i ↦ (y.val + i * d : ZMod (p * d))`
    have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hcard : (univ.filter (fun x : ZMod (p * d) => φ x = y)).card = (univ : Finset (Fin p)).card := by
      symm
      apply card_bij (fun (i : Fin p) _ => ((y.val + i.1 * d : ℕ) : ZMod (p * d)))
      · intro i _
        simp only [mem_filter, mem_univ, true_and, φ]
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
        simp only [mem_filter, mem_univ, true_and, φ] at hx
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
        refine ⟨⟨x.val / d, hq_lt⟩, mem_univ _, ?_⟩
        have hdecomp : y.val + x.val / d * d = x.val := by
          have := Nat.div_add_mod x.val d
          rw [hxval] at this
          linarith
        rw [hdecomp, ZMod.natCast_zmod_val]
    rw [hcard, card_univ, Fintype.card_fin]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

private lemma periodic_factors_castHom {p d : ℕ} [NeZero d] [NeZero (p * d)] {β : Type*}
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

/-- Gauss congruence for `Teven`: for any prime `p`, `r ≥ 1`, `k ≥ 1`, and `s`,
`(p ^ r : ℤ) ∣ (Teven (p ^ r * k) s : ℤ) - (Teven (p ^ (r - 1) * k) s : ℤ)`. -/
private lemma Teven_gauss_congruence {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) (s : ℕ) :
    (p ^ r : ℤ) ∣ (Teven (p ^ r * k) s : ℤ) - (Teven (p ^ (r - 1) * k) s : ℤ) := by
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
    have hdvd1 := zmod_action_prime_pow_dvd (α := EvenSurjZMod (2 * (2 ^ r * k)) s)
      (M := 2 * (2 ^ r * k)) (p := 2) (e := r + 1) (t := k) hp (by omega) hk hM2
    dsimp only at hdvd1
    rw [Nat.add_sub_cancel] at hdvd1
    let h₀ : Multiplicative (ZMod (2 * (2 ^ r * k))) :=
      Multiplicative.ofAdd ((2 ^ r * k : ℕ) : ZMod (2 * (2 ^ r * k)))
    have hne_half : NeZero (2 ^ r * k) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos (pow_pos (by omega : 0 < 2) r) (by omega))⟩
    have hM_half : 2 * (2 ^ r * k) = 2 * (2 ^ r * k) := rfl
    -- Bijection between `{f : EvenSurjZMod (2 * (2^r * k)) s // h₀ • f = f}` and `{g : ZMod (2^r * k) → Fin s // Surjective g}`
    let SurjHalf := { g : ZMod (2 ^ r * k) → Fin s // Function.Surjective g }
    have hcard_fix :
        Fintype.card { f : EvenSurjZMod (2 * (2 ^ r * k)) s // h₀ • f = f } =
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
            obtain ⟨g', hg'⟩ := periodic_factors_castHom (p := 2) (d := 2 ^ r * k) f hper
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
          · rw [fiber_card_castHom (p := 2) (d := 2 ^ r * k) (by omega) g j]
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
          obtain ⟨g', hg'⟩ := periodic_factors_castHom (p := 2) (d := 2 ^ r * k) f hper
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
    -- Split `SurjHalf` into `EvenSurjZMod (2^r * k) s` and `OddHalf`
    let OddHalf := { g : ZMod (2 ^ r * k) → Fin s //
      Function.Surjective g ∧ ¬ ∀ j : Fin s, Even (univ.filter (fun x => g x = j)).card }
    have hsplit_half :
        Fintype.card SurjHalf =
          Fintype.card (EvenSurjZMod (2 ^ r * k) s) + Fintype.card OddHalf := by
      have heq1 : EvenSurjZMod (2 ^ r * k) s ≃
          { g : SurjHalf // ∀ j : Fin s, Even (univ.filter (fun x => g.1 x = j)).card } :=
        { toFun := fun ⟨g, h1, h2⟩ => ⟨⟨g, h1⟩, h2⟩
          invFun := fun ⟨⟨g, h1⟩, h2⟩ => ⟨g, h1, h2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have heq2 : OddHalf ≃
          { g : SurjHalf // ¬ ∀ j : Fin s, Even (univ.filter (fun x => g.1 x = j)).card } :=
        { toFun := fun ⟨g, h1, h2⟩ => ⟨⟨g, h1⟩, h2⟩
          invFun := fun ⟨⟨g, h1⟩, h2⟩ => ⟨g, h1, h2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Fintype.card_congr heq1, Fintype.card_congr heq2]
      have h1 := Fintype.card_subtype_compl
        (p := fun g : SurjHalf => ∀ j : Fin s, Even (univ.filter (fun x => g.1 x = j)).card)
      have h2 := Fintype.card_subtype_le
        (p := fun g : SurjHalf => ∀ j : Fin s, Even (univ.filter (fun x => g.1 x = j)).card)
      omega
    -- Translation action of `Multiplicative (ZMod (2^r * k))` on `OddHalf` has NO fixed points of `+ (2^(r-1) * k)`!
    letI : MulAction (Multiplicative (ZMod (2 ^ r * k))) OddHalf := {
      smul := fun a g =>
        ⟨fun x => g.1 (x + Multiplicative.toAdd a),
         fun j => by
           obtain ⟨y, hy⟩ := g.2.1 j
           exact ⟨y - Multiplicative.toAdd a, by simpa using hy⟩,
         fun hall => g.2.2 fun j => by
           rw [← card_filter_add (Multiplicative.toAdd a) g.1 j]
           exact hall j⟩
      one_smul := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by
        show g (x + Multiplicative.toAdd (1 : Multiplicative (ZMod (2 ^ r * k)))) = g x
        rw [toAdd_one, add_zero])
      mul_smul := fun a b ⟨g, _, _⟩ => Subtype.ext (funext fun x => by
        show g (x + Multiplicative.toAdd (a * b)) =
          g ((x + Multiplicative.toAdd a) + Multiplicative.toAdd b)
        rw [toAdd_mul, add_assoc])
    }
    have hdvd2 := zmod_action_prime_pow_dvd (α := OddHalf)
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
      obtain ⟨g', hg'⟩ := periodic_factors_castHom (p := 2) (d := 2 ^ (r - 1) * k) f' hper'
      have hcard_eq :
          (univ.filter (fun x : ZMod (2 ^ r * k) => g x = j)).card =
          (univ.filter (fun x : ZMod (2 * (2 ^ (r - 1) * k)) =>
            g' (ZMod.castHom (dvd_mul_left (2 ^ (r - 1) * k) 2) (ZMod (2 ^ (r - 1) * k)) x) = j)).card := by
        symm
        apply card_bij (fun x _ => eZ x)
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          change f' x = j
          rw [hg' x]; exact hx
        · intro x1 _ x2 _ h; exact eZ.injective h
        · intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          refine ⟨eZ.symm y, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and]
          have : f' (eZ.symm y) = j := by simpa [f'] using hy
          rwa [hg'] at this
      rw [hcard_eq, fiber_card_castHom (p := 2) (d := 2 ^ (r - 1) * k) (by omega) g' j]
      exact even_two_mul _
    rw [hfix_empty, Nat.sub_zero] at hdvd2
    have hcard_half_eq : Fintype.card (EvenSurjZMod (2 ^ r * k) s) = Teven (2 ^ (r - 1) * k) s := by
      have hmul2 : 2 ^ r * k = 2 * (2 ^ (r - 1) * k) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
      rw [← card_EvenSurjZMod (2 ^ (r - 1) * k) s]
      let eZ : ZMod (2 ^ r * k) ≃ ZMod (2 * (2 ^ (r - 1) * k)) :=
        (ZMod.ringEquivCongr hmul2).toEquiv
      apply Fintype.card_congr
      refine {
        toFun := fun ⟨g, h1, h2⟩ =>
          ⟨fun x => g (eZ.symm x), h1.comp eZ.symm.surjective, fun j => by
            rw [card_filter_equiv eZ.symm g j]; exact h2 j⟩
        invFun := fun ⟨g, h1, h2⟩ =>
          ⟨fun y => g (eZ y), h1.comp eZ.surjective, fun j => by
            rw [card_filter_equiv eZ g j]; exact h2 j⟩
        left_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun y => by simp)
        right_inv := fun ⟨g, _, _⟩ => Subtype.ext (funext fun x => by simp)
      }
    -- Combine: `2^r ∣ Teven (2^r * k) s - card SurjHalf` and `card SurjHalf = Teven (2^(r-1) * k) s + card OddHalf`
    have hdvd1' : 2 ^ r ∣ Fintype.card (EvenSurjZMod (2 * (2 ^ r * k)) s) -
        Fintype.card { f : EvenSurjZMod (2 * (2 ^ r * k)) s // h₀ • f = f } :=
      dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hdvd1
    rw [card_EvenSurjZMod, hcard_fix, hsplit_half, hcard_half_eq] at hdvd1'
    have hle1 : Teven (2 ^ (r - 1) * k) s + Fintype.card OddHalf ≤ Teven (2 ^ r * k) s := by
      rw [← hcard_half_eq, ← hsplit_half, ← hcard_fix, ← card_EvenSurjZMod]
      exact Fintype.card_subtype_le _
    obtain ⟨q1, hq1⟩ := hdvd1'
    obtain ⟨q2, hq2⟩ := hdvd2
    refine ⟨(q1 + q2 : ℤ), ?_⟩
    push_cast
    zify [hle1] at hq1
    linarith
  · -- Case `p` odd: `M = p^r * (2 * k)`, fixed points of `+ (2 * p^(r-1) * k)` are in bijection with `EvenSurjZMod (2 * p^(r-1) * k) s`
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hM_odd : 2 * (p ^ r * k) = p ^ r * (2 * k) := by ring
    have hdvd := zmod_action_prime_pow_dvd (α := EvenSurjZMod (2 * (p ^ r * k)) s)
      (M := 2 * (p ^ r * k)) (p := p) (e := r) (t := 2 * k) hp hr (by omega) hM_odd
    dsimp only at hdvd
    let h₀ : Multiplicative (ZMod (2 * (p ^ r * k))) :=
      Multiplicative.ofAdd ((p ^ (r - 1) * (2 * k) : ℕ) : ZMod (2 * (p ^ r * k)))
    have hd_eq : p ^ (r - 1) * (2 * k) = 2 * (p ^ (r - 1) * k) := by ring
    have hcard_fix :
        Fintype.card { f : EvenSurjZMod (2 * (p ^ r * k)) s // h₀ • f = f } =
          Fintype.card (EvenSurjZMod (2 * (p ^ (r - 1) * k)) s) := by
      let d := 2 * (p ^ (r - 1) * k)
      haveI hne_pd : NeZero (p * d) := ⟨by dsimp only [d]; rw [← hM_eq]; exact hne1.out⟩
      let eZ : ZMod (2 * (p ^ r * k)) ≃+* ZMod (p * d) := ZMod.ringEquivCongr hM_eq
      let φ : ZMod (p * d) →+* ZMod d := ZMod.castHom (dvd_mul_left d p) (ZMod d)
      have hφ_surj : Function.Surjective φ := ZMod.castHom_surjective (dvd_mul_left d p)
      let ψ : ZMod (2 * (p ^ r * k)) →+* ZMod d := φ.comp eZ.toRingHom
      have hψ_surj : Function.Surjective ψ := hφ_surj.comp eZ.surjective
      have hfiber_ψ : ∀ (g : ZMod d → Fin s) (j : Fin s),
          (univ.filter (fun x : ZMod (2 * (p ^ r * k)) => g (ψ x) = j)).card =
          p * (univ.filter (fun y : ZMod d => g y = j)).card := by
        intro g j
        have h1 : (univ.filter (fun x : ZMod (2 * (p ^ r * k)) => g (ψ x) = j)).card =
            (univ.filter (fun z : ZMod (p * d) => g (φ z) = j)).card := by
          apply card_bij (fun x _ => eZ x)
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx
          · intro x1 _ x2 _ h; exact eZ.injective h
          · intro z hz
            simp only [mem_filter, mem_univ, true_and] at hz
            refine ⟨eZ.symm z, ?_, by simp⟩
            simp only [mem_filter, mem_univ, true_and, ψ]
            simpa using hz
        rw [h1, fiber_card_castHom (p := p) (d := d) hp.pos g j]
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
            obtain ⟨g', hg'⟩ := periodic_factors_castHom (p := p) (d := d) f' hper'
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
          · have hcard : (univ.filter (fun x : ZMod (2 * (p ^ r * k)) => f x = j)).card =
                p * (univ.filter (fun y : ZMod d => g y = j)).card := by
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
          obtain ⟨g', hg'⟩ := periodic_factors_castHom (p := p) (d := d) f' hper'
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
    have hle : Teven (p ^ (r - 1) * k) s ≤ Teven (p ^ r * k) s := by
      rw [← card_EvenSurjZMod, ← card_EvenSurjZMod, ← hcard_fix]
      exact Fintype.card_subtype_le _
    rw [card_EvenSurjZMod, hcard_fix, card_EvenSurjZMod] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ), ?_⟩
    push_cast
    zify [hle] at hq
    linarith

private lemma u255929_gauss_congruence (m : ℤ) {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (p ^ r : ℤ) ∣ u255929 m (p ^ r * k) - u255929 m (p ^ (r - 1) * k) := by
  rw [u255929_eq_sum_Teven, u255929_eq_sum_Teven]
  have hle : p ^ (r - 1) * k ≤ p ^ r * k :=
    Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos (by omega))
  have hext :
      (∑ s ∈ range (p ^ (r - 1) * k + 1), m ^ s * (Teven (p ^ (r - 1) * k) s : ℤ)) =
      ∑ s ∈ range (p ^ r * k + 1), m ^ s * (Teven (p ^ (r - 1) * k) s : ℤ) := by
    apply sum_subset (range_mono (by omega))
    intro s _ hnot
    have hgt : p ^ (r - 1) * k < s := by simp only [mem_range, not_lt] at hnot; omega
    rw [Teven_eq_zero_of_lt hgt]
    simp
  rw [hext, ← sum_sub_distrib]
  apply dvd_sum
  intro s _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (Teven_gauss_congruence hp hr hk s) _

/-! ## Step 3: Möbius inversion and divisibility `d ∣ ∑_{e ∣ d} μ(d / e) * u(e)` -/

open scoped ArithmeticFunction.Moebius

private def mobSum (m : ℤ) (d : ℕ) : ℤ :=
  ∑ e ∈ d.divisors, μ (d / e) * u255929 m e

private lemma prime_pow_dvd_mobSum (m : ℤ) {p r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hcop : ¬ p ∣ k) :
    (p ^ r : ℤ) ∣ mobSum m (p ^ r * k) := by
  unfold mobSum
  have hcop_nat : Nat.Coprime (p ^ r) k := (hp.coprime_iff_not_dvd.mpr hcop).pow_left r
  have hmul_div :
      (∑ e ∈ (p ^ r * k).divisors, μ ((p ^ r * k) / e) * u255929 m e) =
      ∑ x ∈ (p ^ r).divisors, ∑ b ∈ k.divisors,
        μ ((p ^ r * k) / (x * b)) * u255929 m (x * b) := by
    rw [← sum_product (f := fun ab : ℕ × ℕ => μ ((p ^ r * k) / (ab.1 * ab.2)) * u255929 m (ab.1 * ab.2))]
    symm
    apply sum_bij (fun ab _ => ab.1 * ab.2)
    · intro ab hab
      simp only [mem_product, Nat.mem_divisors] at hab ⊢
      exact ⟨mul_dvd_mul hab.1.1 hab.2.1, Nat.mul_ne_zero hab.1.2 hab.2.2⟩
    · intro ab1 hab1 ab2 hab2 heq
      simp only [mem_product, Nat.mem_divisors] at hab1 hab2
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
      · simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero r hp.ne_zero⟩,
          ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
      · rw [← Nat.Coprime.gcd_mul _ hcop_nat]
        exact Nat.gcd_eq_left hed
    · intro _ _; rfl
  rw [hmul_div, Nat.divisors_prime_pow hp, sum_map]
  -- For `i ∈ range (r + 1)`, only `i = r` and `i = r - 1` have nonzero `μ(p^(r - i))`!
  have hfactor : ∀ i ∈ range (r + 1),
      (∑ b ∈ k.divisors, μ ((p ^ r * k) / (p ^ i * b)) * u255929 m (p ^ i * b)) =
      μ (p ^ (r - i)) * ∑ b ∈ k.divisors, μ (k / b) * u255929 m (p ^ i * b) := by
    intro i hi
    have hile : i ≤ r := by simp only [mem_range] at hi; omega
    rw [mul_sum]
    apply sum_congr rfl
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
      (∑ x ∈ range (r + 1),
        ∑ b ∈ k.divisors,
          μ ((p ^ r * k) / (p ^ x * b)) * u255929 m (p ^ x * b)) =
      ∑ x ∈ range (r + 1),
        μ (p ^ (r - x)) * ∑ b ∈ k.divisors, μ (k / b) * u255929 m (p ^ x * b) :=
    sum_congr rfl hfactor
  simp only [Function.Embedding.coeFn_mk]
  rw [hsum_eq]
  -- Peel `x = r` and `x = r - 1`; all `x < r - 1` have `r - x ≥ 2`, so `μ(p^(r-x)) = 0`!
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ]
  have hrest :
      ∑ x ∈ range r',
        μ (p ^ (r' + 1 - x)) * ∑ b ∈ k.divisors, μ (k / b) * u255929 m (p ^ x * b) = 0 := by
    apply sum_eq_zero
    intro x hx
    have hxlt : x < r' := mem_range.mp hx
    have hne0 : r' + 1 - x ≠ 0 := by omega
    have hne1 : r' + 1 - x ≠ 1 := by omega
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hne0, if_neg hne1, zero_mul]
  rw [hrest, zero_add]
  simp only [Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, one_mul,
    show r' + 1 - r' = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hp]
  have hdiff :
      -(∑ b ∈ k.divisors, μ (k / b) * u255929 m (p ^ r' * b)) +
        ∑ b ∈ k.divisors, μ (k / b) * u255929 m (p ^ (r' + 1) * b) =
      ∑ b ∈ k.divisors, μ (k / b) * (u255929 m (p ^ (r' + 1) * b) - u255929 m (p ^ r' * b)) := by
    rw [add_comm, ← sub_eq_add_neg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    ring
  rw [show (-1 : ℤ) * _ = -_ by ring, hdiff]
  apply dvd_sum
  intro b hb
  have hbpos : 1 ≤ b := Nat.pos_of_mem_divisors hb
  exact dvd_mul_of_dvd_right (u255929_gauss_congruence m hp (by omega) hbpos) _

private lemma dvd_mobSum (m : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) ∣ mobSum m d := by
  have hprod : (d : ℤ) = ∏ q ∈ d.primeFactors, ((q ^ d.factorization q : ℕ) : ℤ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (show d ≠ 0 by omega)]
    push_cast
    rfl
  rw [hprod]
  apply prod_dvd_of_coprime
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
    change ((q ^ e : ℕ) : ℤ) ∣ mobSum m d
    rw [hd_eq']
    simpa [Nat.cast_pow] using prime_pow_dvd_mobSum m hqp he hk'_pos hq_ndvd

private def c255929 (m : ℤ) (d : ℕ) : ℤ :=
  mobSum m d / (d : ℤ)

private lemma sum_divisors_c255929 (m : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * c255929 m d = u255929 m n := by
  have hmul : ∀ d ∈ n.divisors, (d : ℤ) * c255929 m d = mobSum m d := by
    intro d hd
    have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    unfold c255929
    exact Int.mul_ediv_cancel' (dvd_mobSum m d hdpos)
  rw [sum_congr rfl hmul]
  unfold mobSum
  have hswap :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, μ (d / e) * u255929 m e) =
      ∑ e ∈ n.divisors, u255929 m e * ∑ t ∈ (n / e).divisors, μ t := by
    rw [sum_sigma']
    let target := n.divisors.sigma fun e => (n / e).divisors
    have hbij :
        (∑ p ∈ n.divisors.sigma Nat.divisors, μ (p.1 / p.2) * u255929 m p.2) =
        ∑ q ∈ target, u255929 m q.1 * μ q.2 := by
      apply sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩)
      · intro ⟨d, e⟩ hp
        simp only [mem_sigma, Nat.mem_divisors, target] at hp ⊢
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
        simp only [mem_sigma, Nat.mem_divisors] at hp1 hp2
        have he : e1 = e2 := congrArg Sigma.fst heq
        have hq : d1 / e1 = d2 / e2 := by
          have := congrArg Sigma.snd heq; simpa using this
        subst he
        have hd : d1 = d2 := by
          rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, hq]
        subst hd
        rfl
      · intro ⟨e, t⟩ hq
        simp only [mem_sigma, Nat.mem_divisors, target] at hq
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos hq.1.1 (by omega)
        have hte_dvd : e * t ∣ n := by
          obtain ⟨q, hq'⟩ := hq.2.1
          have h1 : n = e * (n / e) := (Nat.mul_div_cancel' hq.1.1).symm
          rw [h1, hq']
          exact ⟨q, by ring⟩
        refine ⟨⟨e * t, e⟩, ?_, ?_⟩
        · simp only [mem_sigma, Nat.mem_divisors]
          exact ⟨⟨hte_dvd, by omega⟩, ⟨dvd_mul_right e t, by
            have htpos : 0 < t := Nat.pos_of_dvd_of_pos hq.2.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hq.1.1) hepos)
            exact Nat.mul_ne_zero (by omega) (by omega)⟩⟩
        · simp [Nat.mul_div_cancel_left t hepos]
      · intro ⟨d, e⟩ _; ring
    rw [hbij]
    dsimp only [target]
    rw [sum_sigma]
    apply sum_congr rfl
    intro e _
    rw [mul_sum]
  rw [hswap]
  have hsingle :
      (∑ e ∈ n.divisors, u255929 m e * ∑ t ∈ (n / e).divisors, μ t) =
      u255929 m n * ∑ t ∈ (n / n).divisors, μ t := by
    apply sum_eq_single n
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

/-! ## Step 4: Finite Euler product `E_N ∈ ℤ⟦X⟧` and matching with `expSeries255929 m` -/

private noncomputable def geomPS (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geomPS (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d : PowerSeries ℤ) * geomPS d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [geomPS, coeff_mk, coeff_one]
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

private noncomputable def eulerFactor (d : ℕ) (c : ℤ) : PowerSeries ℤ :=
  if 0 ≤ c then (geomPS d) ^ c.toNat else (1 - X ^ d) ^ (-c).toNat

private noncomputable def eulerFinProd (m : ℤ) (N : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)

private lemma constantCoeff_geomPS (d : ℕ) :
    constantCoeff (geomPS d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [geomPS]

private lemma constantCoeff_eulerFactor (d : ℕ) (hd : 1 ≤ d) (c : ℤ) :
    constantCoeff (eulerFactor d c) = 1 := by
  unfold eulerFactor
  split_ifs
  · rw [map_pow, constantCoeff_geomPS, one_pow]
  · rw [map_pow, map_sub, map_one, map_pow, constantCoeff_X,
      zero_pow (by omega), sub_zero, one_pow]

private lemma constantCoeff_eulerFinProd (m : ℤ) (N : ℕ) :
    constantCoeff (eulerFinProd m N) = 1 := by
  unfold eulerFinProd
  rw [map_prod]
  apply prod_eq_one
  intro d hd
  exact constantCoeff_eulerFactor d (mem_Icc.mp hd).1 _

private noncomputable def toQ : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)

private lemma derivative_toQ_eulerFactor (d : ℕ) (hd : 1 ≤ d) (c : ℤ) :
    X * derivative ℚ (toQ (eulerFactor d c)) =
      (((d : ℤ) * c : ℤ) : ℚ) •
        (X ^ d * toQ (geomPS d) * toQ (eulerFactor d c)) := by
  have hinv : (1 - X ^ d : PowerSeries ℚ) * toQ (geomPS d) = 1 := by
    have h := congrArg toQ (one_sub_X_pow_mul_geomPS d hd)
    simpa [toQ] using h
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
  have hderiv_geom : X * derivative ℚ (toQ (geomPS d)) =
      (d : ℚ) • (X ^ d * toQ (geomPS d) * toQ (geomPS d)) := by
    have h0 := congrArg (fun s => X * derivative ℚ s) hinv
    rw [Derivation.map_one_eq_zero, mul_zero, Derivation.leibniz] at h0
    have h1 := congrArg (fun s => toQ (geomPS d) * s) h0
    simp only [mul_zero, mul_add] at h1
    have hterm1 :
        toQ (geomPS d) * (X * (((1 : PowerSeries ℚ) - X ^ d) • derivative ℚ (toQ (geomPS d)))) =
        X * derivative ℚ (toQ (geomPS d)) := by
      simp only [smul_eq_mul]
      calc
        toQ (geomPS d) * (X * (((1 : PowerSeries ℚ) - X ^ d) * derivative ℚ (toQ (geomPS d))))
            = ((1 - X ^ d) * toQ (geomPS d)) * (X * derivative ℚ (toQ (geomPS d))) := by ring
        _ = X * derivative ℚ (toQ (geomPS d)) := by rw [hinv, one_mul]
    have hterm2 :
        toQ (geomPS d) * (X * (toQ (geomPS d) • derivative ℚ ((1 : PowerSeries ℚ) - X ^ d))) =
        -((d : ℚ) • (X ^ d * toQ (geomPS d) * toQ (geomPS d))) := by
      simp only [smul_eq_mul]
      calc
        toQ (geomPS d) * (X * (toQ (geomPS d) * derivative ℚ (1 - X ^ d)))
            = (toQ (geomPS d) * toQ (geomPS d)) * (X * derivative ℚ (1 - X ^ d)) := by ring
        _ = (toQ (geomPS d) * toQ (geomPS d)) * -((d : ℚ) • X ^ d) := by rw [hderiv_base]
        _ = -((d : ℚ) • (X ^ d * toQ (geomPS d) * toQ (geomPS d))) := by
              rw [mul_neg, mul_smul_comm]; congr 2; ring
    rw [hterm1, hterm2] at h1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
  unfold eulerFactor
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
      have hpow : (toQ (geomPS d)) ^ (k + 1) = toQ (geomPS d) * (toQ (geomPS d)) ^ k := pow_succ' _ _
      simp only [Nat.add_sub_cancel]
      calc
        X * (((k + 1 : ℕ) : PowerSeries ℚ) * (toQ (geomPS d)) ^ k *
            derivative ℚ (toQ (geomPS d)))
            = ((k + 1 : ℕ) : ℚ) • ((toQ (geomPS d)) ^ k *
                (X * derivative ℚ (toQ (geomPS d)))) := by
              rw [Algebra.smul_def]; simp only [map_natCast]; ring
        _ = ((k + 1 : ℕ) : ℚ) • ((toQ (geomPS d)) ^ k *
              ((d : ℚ) • (X ^ d * toQ (geomPS d) * toQ (geomPS d)))) := by
              rw [hderiv_geom]
        _ = (((d : ℤ) * c : ℤ) : ℚ) • (X ^ d * toQ (geomPS d) * (toQ (geomPS d)) ^ (k + 1)) := by
              rw [mul_smul_comm, smul_smul, hk_cast]
              push_cast
              rw [mul_comm (c : ℚ) (d : ℚ)]
              congr 1
              rw [hpow]; ring
  · have htoQ_base : toQ (1 - X ^ d) = (1 - X ^ d : PowerSeries ℚ) := by
      simp [toQ]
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
        _ = (((d : ℤ) * c : ℤ) : ℚ) • (X ^ d * toQ (geomPS d) * (1 - X ^ d) ^ (k + 1)) := by
              rw [hk_cast]
              push_cast
              have hcoef : -(-(c : ℚ) * (d : ℚ)) = (d : ℚ) * (c : ℚ) := by ring
              rw [hcoef]
              congr 1
              calc
                X ^ d * (1 - X ^ d) ^ k
                    = X ^ d * ((1 - X ^ d) * toQ (geomPS d)) * (1 - X ^ d) ^ k := by
                      rw [hinv, mul_one]
                _ = X ^ d * toQ (geomPS d) * ((1 - X ^ d) * (1 - X ^ d) ^ k) := by ring
                _ = X ^ d * toQ (geomPS d) * (1 - X ^ d) ^ (k + 1) := by rw [← hpow]

private lemma derivative_toQ_eulerFinProd (m : ℤ) (N : ℕ) :
    X * derivative ℚ (toQ (eulerFinProd m N)) =
      (∑ d ∈ Icc 1 N,
        (((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) *
        toQ (eulerFinProd m N) := by
  unfold eulerFinProd
  induction N with
  | zero => simp [toQ]
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : N + 1 ∉ Icc 1 N := by simp
    rw [hIcc, Finset.prod_insert hnot, map_mul, Derivation.leibniz, mul_add]
    simp only [smul_eq_mul]
    rw [sum_insert hnot, add_mul]
    have h1 :
        X * (toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
          derivative ℚ (toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)))) =
        (∑ d ∈ Icc 1 N,
          (((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) *
          (toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
            toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d))) := by
      calc
        X * (toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
            derivative ℚ (toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d))))
            = toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
                (X * derivative ℚ
                  (toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)))) := by ring
        _ = toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
              ((∑ d ∈ Icc 1 N,
                (((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) *
                toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d))) := by rw [ih]
        _ = _ := by ring
    have h2 :
        X * (toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)) *
          derivative ℚ (toQ (eulerFactor (N + 1) (c255929 m (N + 1))))) =
        ((((N + 1 : ℕ) : ℤ) * c255929 m (N + 1) : ℤ) : ℚ) •
          (X ^ (N + 1) * toQ (geomPS (N + 1))) *
          (toQ (eulerFactor (N + 1) (c255929 m (N + 1))) *
            toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d))) := by
      calc
        X * (toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)) *
            derivative ℚ (toQ (eulerFactor (N + 1) (c255929 m (N + 1)))))
            = toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)) *
                (X * derivative ℚ
                  (toQ (eulerFactor (N + 1) (c255929 m (N + 1))))) := by ring
        _ = toQ (∏ d ∈ Icc 1 N, eulerFactor d (c255929 m d)) *
              (((((N + 1 : ℕ) : ℤ) * c255929 m (N + 1) : ℤ) : ℚ) •
                (X ^ (N + 1) * toQ (geomPS (N + 1)) *
                  toQ (eulerFactor (N + 1) (c255929 m (N + 1))))) := by
              rw [derivative_toQ_eulerFactor (N + 1) (by omega)]
        _ = _ := by
              rw [mul_smul_comm, smul_mul_assoc]
              congr 1; ring
    rw [h1, h2, add_comm]

private lemma derivative_expSeries255929 (m : ℤ) :
    X * derivative ℚ (expSeries255929 m) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (u255929 m n : ℚ)) * expSeries255929 m := by
  unfold expSeries255929
  have hconst0 : constantCoeff (logSeries255929 m) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logSeries255929]
  have hsubst : HasSubst (logSeries255929 m) :=
    HasSubst.of_constantCoeff_zero' hconst0
  rw [derivative_subst hsubst, PowerSeries.derivative_exp]
  have hXdlog :
      X * derivative ℚ (logSeries255929 m) =
        PowerSeries.mk fun n => if n = 0 then 0 else (u255929 m n : ℚ) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [logSeries255929, coeff_mk, show n + 1 ≠ 0 by omega, ↓reduceIte]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hne ⊢
      field_simp [hne]
  calc
    X * ((PowerSeries.exp ℚ).subst (logSeries255929 m) *
        derivative ℚ (logSeries255929 m))
        = (X * derivative ℚ (logSeries255929 m)) *
            (PowerSeries.exp ℚ).subst (logSeries255929 m) := by ring
    _ = (PowerSeries.mk fun n => if n = 0 then 0 else (u255929 m n : ℚ)) *
          (PowerSeries.exp ℚ).subst (logSeries255929 m) := by rw [hXdlog]

private lemma coeff_expSeries_eq_toQ_eulerFinProd (m : ℤ) (N : ℕ) :
    ∀ n ≤ N, coeff n (expSeries255929 m) =
      coeff n (toQ (eulerFinProd m N)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
      have h1 : constantCoeff (expSeries255929 m) = 1 := by
        unfold expSeries255929
        have hconst0 : constantCoeff (logSeries255929 m) = 0 := by
          rw [← coeff_zero_eq_constantCoeff_apply]
          simp [logSeries255929]
        rw [← coeff_zero_eq_constantCoeff_apply,
          coeff_subst' (HasSubst.of_constantCoeff_zero' hconst0)]
        rw [finsum_eq_single _ 0]
        · simp
        · intro d hd
          rw [coeff_zero_eq_constantCoeff_apply, map_pow, hconst0, zero_pow hd, smul_zero]
      have h2 : constantCoeff (toQ (eulerFinProd m N)) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, toQ, PowerSeries.coeff_map,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerFinProd, map_one]
      rw [h1, h2]
    | succ n =>
      -- Compare `coeff (n + 1)` of `X * derivative` on both sides!
      have hL := congrArg (coeff (n + 1)) (derivative_expSeries255929 m)
      have hR := congrArg (coeff (n + 1)) (derivative_toQ_eulerFinProd m N)
      rw [coeff_succ_X_mul, coeff_derivative] at hL hR
      have hrhs_eq :
          coeff (n + 1)
            ((PowerSeries.mk fun k => if k = 0 then 0 else (u255929 m k : ℚ)) * expSeries255929 m) =
          coeff (n + 1)
            ((∑ d ∈ Icc 1 N,
              (((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) *
              toQ (eulerFinProd m N)) := by
        rw [coeff_mul, coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (PowerSeries.mk fun k => if k = 0 then 0 else (u255929 m k : ℚ)) *
              coeff j (expSeries255929 m)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (∑ d ∈ Icc 1 N,
              (((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) *
              coeff j (toQ (eulerFinProd m N)))]
        apply sum_congr rfl
        intro i hi
        have hile : i ≤ n + 1 := by simp only [mem_range] at hi; omega
        cases i with
        | zero =>
          simp only [coeff_mk, ↓reduceIte, zero_mul, map_sum]
          have h0 :
              ∑ d ∈ Icc 1 N,
                coeff 0
                  ((((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) = 0 := by
            apply sum_eq_zero
            intro d hd
            have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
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
              (∑ d ∈ Icc 1 N,
                coeff (i + 1)
                  ((((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d)))) =
              ∑ d ∈ (i + 1).divisors, (((d : ℤ) * c255929 m d : ℤ) : ℚ) := by
            have hterm : ∀ d ∈ Icc 1 N,
                coeff (i + 1)
                  ((((d : ℤ) * c255929 m d : ℤ) : ℚ) • (X ^ d * toQ (geomPS d))) =
                if d ∣ i + 1 then (((d : ℤ) * c255929 m d : ℤ) : ℚ) else 0 := by
              intro d hd
              have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
              rw [map_smul, smul_eq_mul, coeff_X_pow_mul']
              by_cases hle : d ≤ i + 1
              · rw [if_pos hle]
                simp only [toQ, PowerSeries.coeff_map, geomPS, coeff_mk]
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
            rw [sum_congr rfl hterm, ← sum_filter]
            apply sum_congr
            · ext d
              simp only [mem_filter, mem_Icc, Nat.mem_divisors]
              constructor
              · intro ⟨⟨_, _⟩, hdvd⟩
                exact ⟨hdvd, by omega⟩
              · intro ⟨hdvd, _⟩
                have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
                have hdle : d ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd
                exact ⟨⟨hd1, by omega⟩, hdvd⟩
            · intro d _; rfl
          rw [hcoeff_log]
          have hsum := sum_divisors_c255929 m (i + 1) (by omega)
          have hcast := congrArg (Int.cast (R := ℚ)) hsum
          simpa using hcast.symm
      have heq_mul : coeff (n + 1) (expSeries255929 m) * ((n : ℚ) + 1) =
          coeff (n + 1) (toQ (eulerFinProd m N)) * ((n : ℚ) + 1) := by
        rw [hL, hrhs_eq, ← hR]
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne heq_mul

private lemma main_proof :
    ∀ (m : ℤ) (n : ℕ), ∃ z : ℤ, coeff n (expSeries255929 m) = (z : ℚ) := by
  intro m n
  refine ⟨coeff n (eulerFinProd m n), ?_⟩
  rw [coeff_expSeries_eq_toQ_eulerFinProd m n n le_rfl]
  simp [toQ]

end OMA.P_oeis_a255929

open OMA.S_oeis_a255929 OMA.P_oeis_a255929 in
theorem OMA.solution : type_of% @OMA.S_oeis_a255929.main :=
  main_proof
