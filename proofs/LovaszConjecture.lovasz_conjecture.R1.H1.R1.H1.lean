import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1

/-!
# Alspach (1979) for Hamiltonian paths: connected vertex-transitive graphs of order `2q`

Every connected vertex-transitive graph of order `2q` (`q` an odd prime) has a Hamiltonian path.

* If `q ^ 2 ∣ |Aut G|`, a Sylow `q`-subgroup `P` has order `q ^ 2` and two `q`-orbits `O₀, O₁`;
  for each `i`, the kernel of `P` on `O_i` acts transitively on `O_{1-i}`, so connectivity
  forces every edge between `O₀` and `O₁` to be present, giving a spanning `K_{q,q}`.
* Otherwise `q ^ 2 ∤ |Aut G|`, so every automorphism `σ` of order `q` acts without fixed points
  and partitions `V` into two `q`-orbits `O₀, O₁`. If some vertex in `O₀` has at least two
  neighbors in `O₁`, alternating cross-edges yields a Hamiltonian cycle. Otherwise the edges
  between `O₀` and `O₁` form a perfect matching; vertex-transitivity and connectivity force
  edges inside both `O₀` and `O₁`, giving Hamiltonian paths in each orbit joined across a
  matching edge.
-/

namespace OMA.Alspach2q

open SimpleGraph LovaszConjecture
open OMA.R_LovaszConjecture_lovasz_conjecture_R1
open OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1

variable {V : Type}

private lemma not_sq_dvd_factorial {q : ℕ} (hq : q.Prime) : ¬ q ^ 2 ∣ Nat.factorial q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [Nat.factorial_succ, sq, Nat.mul_dvd_mul_iff_left (Nat.succ_pos m), hq.dvd_factorial]
  omega

private lemma not_cube_dvd_two_mul_factorial {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 3 ∣ Nat.factorial (2 * q) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hlt : ∀ m : ℕ, m < q → ¬ q ^ 2 ∣ Nat.factorial (q + m) := by
    intro m hm
    induction m with
    | zero => simpa using not_sq_dvd_factorial hq
    | succ m ih =>
      rw [← add_assoc, Nat.factorial_succ]
      intro hdvd
      have hnd : ¬ q ∣ q + m + 1 := by
        rintro ⟨k, hk⟩
        have hk1 : 1 < k := by nlinarith
        have hk2 : k < 2 := by nlinarith
        omega
      have hcop : Nat.Coprime (q ^ 2) (q + m + 1) :=
        Nat.Coprime.pow_left 2 ((hq.coprime_iff_not_dvd).mpr hnd)
      exact ih (by omega) (hcop.dvd_of_dvd_mul_left hdvd)
  have hpred : ¬ q ^ 2 ∣ Nat.factorial (2 * q - 1) := by
    have heq : q + (q - 1) = 2 * q - 1 := by omega
    rw [← heq]
    exact hlt (q - 1) (by omega)
  have h2q : 2 * q = (2 * q - 1) + 1 := by omega
  intro hdvd
  rw [h2q, Nat.factorial_succ] at hdvd
  have hq2q : (2 * q - 1) + 1 = q * 2 := by omega
  rw [hq2q, mul_assoc] at hdvd
  have hpow : q ^ 3 = q * q ^ 2 := by ring
  rw [hpow, Nat.mul_dvd_mul_iff_left hq.pos] at hdvd
  have hnd2 : ¬ q ∣ 2 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
    · exact hq.ne_one h1
    · exact hq2 h2
  have hcop2 : Nat.Coprime (q ^ 2) 2 := Nat.Coprime.pow_left 2 ((hq.coprime_iff_not_dvd).mpr hnd2)
  exact hpred (hcop2.dvd_of_dvd_mul_left hdvd)

private lemma connected_bridge (G : SimpleGraph V) (hc : G.Connected) (O₀ O₁ : Set V)
    (hdisj : Disjoint O₀ O₁) (huniv : O₀ ∪ O₁ = Set.univ)
    (hne₀ : O₀.Nonempty) (hne₁ : O₁.Nonempty) :
    ∃ u ∈ O₀, ∃ v ∈ O₁, G.Adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨u₀, hu₀⟩ := hne₀
  obtain ⟨u₁, hu₁⟩ := hne₁
  have hclosed : ∀ x y : V, x ∈ O₀ → G.Adj x y → y ∈ O₀ := by
    intro x y hx hxy
    have hy : y ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ y
    rcases hy with hy₀ | hy₁
    · exact hy₀
    · exact absurd hxy (hno x hx y hy₁)
  obtain ⟨p⟩ := hc.preconnected u₀ u₁
  have hu₁O₀ : u₁ ∈ O₀ := reach_closed G O₀ hclosed p hu₀
  exact hdisj.le_bot ⟨hu₁O₀, hu₁⟩

private lemma disjoint_orbits {M : Type*} [Group M] [MulAction M V] (H : Subgroup M)
    {u₀ u₁ : V} (hnot : u₁ ∉ MulAction.orbit H u₀) :
    Disjoint (MulAction.orbit H u₀) (MulAction.orbit H u₁) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, hab⟩
  apply hnot
  refine ⟨⟨b⁻¹ * a, H.mul_mem (H.inv_mem hb) ha⟩, ?_⟩
  change (b⁻¹ * a) • u₀ = u₁
  change b • u₁ = a • u₀ at hab
  rw [mul_smul, ← hab, inv_smul_smul]

private lemma union_eq_univ_of_ncard [Fintype V] {q : ℕ} (hcard : Fintype.card V = 2 * q)
    {O₀ O₁ : Set V} (hdisj : Disjoint O₀ O₁) (h0 : O₀.ncard = q) (h1 : O₁.ncard = q) :
    O₀ ∪ O₁ = Set.univ := by
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard, Set.ncard_union_eq hdisj, h0, h1]
  omega

private lemma smul_pow_mod_orderOf {M : Type*} [Group M] [MulAction M V] (σ : M) {q : ℕ}
    (hσ : orderOf σ = q) (k : ℕ) (w : V) : σ ^ k • w = σ ^ (k % q) • w := by
  congr 1
  rw [← hσ, pow_mod_orderOf]

private lemma exists_pow_lt_of_mem_zpowers_orbit {M : Type*} [Group M] [Finite M] [MulAction M V]
    (σ : M) {q : ℕ} (hq : 0 < q) (hσ : orderOf σ = q) {w x : V}
    (hx : x ∈ MulAction.orbit (Subgroup.zpowers σ) w) :
    ∃ i < q, σ ^ i • w = x := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hg)
  exact ⟨n % q, Nat.mod_lt _ hq, (smul_pow_mod_orderOf σ hσ n w).symm⟩

private lemma exists_mul_mod_eq {q t : ℕ} (hq : q.Prime) (ht0 : 0 < t) (htq : t < q) (i : ℕ)
    (hi : i < q) : ∃ m < q, (m * t) % q = i := by
  have hcop : Nat.Coprime t q := ((hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht0 htq)).symm
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
  refine ⟨(i * r) % q, Nat.mod_lt _ hq.pos, ?_⟩
  calc ((i * r) % q * t) % q
      = (i * r * t) % q := by rw [Nat.mod_mul_mod]
    _ = (i * (t * r)) % q := by ring_nf
    _ = (i * ((t * r) % q)) % q := by rw [Nat.mul_mod_mod]
    _ = (i * 1) % q := by rw [hr]
    _ = i := by rw [mul_one, Nat.mod_eq_of_lt hi]

private lemma mul_mod_injOn {q t : ℕ} (hq : q.Prime) (ht0 : 0 < t) (htq : t < q)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < q) (hm₂ : m₂ < q) (heq : (m₁ * t) % q = (m₂ * t) % q) :
    m₁ = m₂ := by
  have hcop : Nat.Coprime t q := ((hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht0 htq)).symm
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
  have h1 : (m₁ * (t * r)) % q = (m₂ * (t * r)) % q := by
    calc (m₁ * (t * r)) % q
        = ((m₁ * t) % q * r) % q := by rw [← mul_assoc, Nat.mod_mul_mod]
      _ = ((m₂ * t) % q * r) % q := by rw [heq]
      _ = (m₂ * (t * r)) % q := by rw [Nat.mod_mul_mod, mul_assoc]
  rw [← Nat.mul_mod_mod m₁, hr, mul_one, Nat.mod_eq_of_lt hm₁] at h1
  rw [← Nat.mul_mod_mod m₂, hr, mul_one, Nat.mod_eq_of_lt hm₂] at h1
  exact h1

private lemma case_not_sq_dvd [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hcard : Fintype.card V = 2 * q)
    (hc : G.Connected) (ht : IsVertexTransitive G) (hndvd : ¬ q ^ 2 ∣ Nat.card (G ≃g G)) :
    HasHamiltonianPath G := by
  classical
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have := autFinite G
  have hneV : Nonempty V := hc.nonempty
  have hdvd : q ∣ Nat.card (G ≃g G) := by
    have h1 := card_dvd_card_aut G ht
    rw [Nat.card_eq_fintype_card, hcard] at h1
    exact dvd_trans (dvd_mul_left q 2) h1
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype (G ≃g G) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ : ∃ σ : G ≃g G, orderOf σ = q :=
    exists_prime_orderOf_dvd_card' q hdvd
  have hfix : ∀ v : V, σ • v ≠ v := by
    intro v hv
    apply hndvd
    have hmem : σ ∈ MulAction.stabilizer (G ≃g G) v := hv
    have hdvdS : q ∣ Nat.card (MulAction.stabilizer (G ≃g G) v) := by
      have h1 := Subgroup.card_subgroup_dvd_card
        (Subgroup.zpowers (⟨σ, hmem⟩ : MulAction.stabilizer (G ≃g G) v))
      have h2 : Nat.card (Subgroup.zpowers (⟨σ, hmem⟩ : MulAction.stabilizer (G ≃g G) v)) = q := by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hσ]
      exact h2 ▸ h1
    have := isPretransitive_of_isVertexTransitive G ht
    have hidx : (MulAction.stabilizer (G ≃g G) v).index = 2 * q := by
      rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, hcard]
    have hmul : (MulAction.stabilizer (G ≃g G) v).index *
        Nat.card (MulAction.stabilizer (G ≃g G) v) = Nat.card (G ≃g G) :=
      Subgroup.index_mul_card _
    rw [hidx, mul_assoc] at hmul
    rw [← hmul, sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left q hdvdS) 2
  set Q := Subgroup.zpowers σ
  have hQcard : Nat.card Q = q := by rw [Nat.card_zpowers, hσ]
  have horb_card : ∀ v : V, (MulAction.orbit Q v).ncard = q := by
    intro v
    have hdvdQ : (MulAction.orbit Q v).ncard ∣ q := by
      rw [← hQcard, ← MulAction.index_stabilizer]
      exact Subgroup.index_dvd_card _
    rcases (Nat.dvd_prime hq).mp hdvdQ with h1 | hq'
    · exfalso
      have hsub : ({v, σ • v} : Set V) ⊆ MulAction.orbit Q v := by
        intro x hx
        rcases hx with rfl | rfl
        · exact MulAction.mem_orbit_self _
        · exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
      have h2 := Set.ncard_le_ncard hsub
      rw [Set.ncard_pair (Ne.symm (hfix v)), h1] at h2
      omega
    · exact hq'
  obtain ⟨u₀⟩ := hneV
  set O₀ := MulAction.orbit Q u₀
  have hO₀ : O₀.ncard = q := horb_card u₀
  have hexu₁ : ∃ u₁ : V, u₁ ∉ O₀ := by
    by_contra hall
    push Not at hall
    have heq : O₀ = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hc1 := congrArg Set.ncard heq
    rw [hO₀, Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hc1
    omega
  obtain ⟨u₁, hu₁⟩ := hexu₁
  set O₁ := MulAction.orbit Q u₁
  have hO₁ : O₁.ncard = q := horb_card u₁
  have hdisj : Disjoint O₀ O₁ := disjoint_orbits Q hu₁
  have huniv : O₀ ∪ O₁ = Set.univ := union_eq_univ_of_ncard hcard hdisj hO₀ hO₁
  obtain ⟨u, huO₀, v, hvO₁, huv⟩ := connected_bridge G hc O₀ O₁ hdisj huniv
    ⟨u₀, MulAction.mem_orbit_self u₀⟩ ⟨u₁, MulAction.mem_orbit_self u₁⟩
  have hO₀' : O₀ = MulAction.orbit Q u := (MulAction.orbit_eq_iff.mpr huO₀).symm
  have hO₁' : O₁ = MulAction.orbit Q v := (MulAction.orbit_eq_iff.mpr hvO₁).symm
  have hinj_smul : ∀ w : V, Set.InjOn (fun i : ℕ => σ ^ i • w) (Set.Iio q) := by
    intro w
    simpa [hσ] using pow_smul_injOn σ (by rw [hσ]; exact hq) w (hfix w)
  by_cases hcross : ∃ s : ℕ, 0 < s ∧ s < q ∧ G.Adj u (σ ^ s • v)
  · obtain ⟨s, hs0, hsq, hadjs⟩ := hcross
    set t := q - s
    have ht0 : 0 < t := by omega
    have htq : t < q := by omega
    let x : ℕ → V := fun m => σ ^ (m * t) • u
    let y : ℕ → V := fun m => σ ^ (m * t) • v
    have hxy : ∀ m, G.Adj (x m) (y m) := by
      intro m
      exact (σ ^ (m * t)).map_adj_iff.mpr huv
    have hyx : ∀ m, G.Adj (y m) (x (m + 1)) := by
      intro m
      rw [G.adj_comm]
      have h1 : y m = σ ^ ((m + 1) * t) • (σ ^ s • v) := by
        simp only [y, ← mul_smul, ← pow_add]
        have hpow : σ ^ (m * t) = σ ^ ((m + 1) * t + s) := by
          have heq : (m + 1) * t + s = m * t + q := by
            rw [Nat.add_mul, one_mul, add_assoc, show t + s = q by omega]
          rw [heq, pow_add, ← hσ, pow_orderOf_eq_one, mul_one]
        rw [hpow]
      rw [h1]
      exact (σ ^ ((m + 1) * t)).map_adj_iff.mpr hadjs
    let seg : ℕ → List V := fun m => [x m, y m]
    let build : ℕ → List V := fun k => (List.range (k + 1)).flatMap seg
    have hbuild : ∀ k, (build k).IsChain G.Adj ∧ (build k).getLast? = some (y k) ∧
        (∀ z, z ∈ build k ↔ ∃ m ≤ k, z = x m ∨ z = y m) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · simp [build, seg, hxy 0]
        · simp [build, seg]
        · intro z
          simp [build, seg]
      | succ k ih =>
        obtain ⟨ich, ilast, imem⟩ := ih
        have hbs : build (k + 1) = build k ++ seg (k + 1) := by
          simp only [build, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [hbs]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.isChain_append]
          refine ⟨ich, ?_, ?_⟩
          · simp [seg, hxy (k + 1)]
          · intro a ha b hb
            rw [ilast, Option.mem_def, Option.some_inj] at ha
            simp only [seg, List.head?_cons, Option.mem_def, Option.some_inj] at hb
            subst ha; subst hb
            exact hyx k
        · simp [seg]
        · intro z
          rw [List.mem_append, imem]
          simp only [seg, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨m, hm, h⟩ | (rfl | rfl))
            · exact ⟨m, by omega, h⟩
            · exact ⟨k + 1, le_rfl, Or.inl rfl⟩
            · exact ⟨k + 1, le_rfl, Or.inr rfl⟩
          · rintro ⟨m, hm, h⟩
            rcases Nat.lt_or_ge m (k + 1) with hlt | hge
            · exact Or.inl ⟨m, by omega, h⟩
            · obtain rfl : m = k + 1 := by omega
              exact Or.inr h
    obtain ⟨fch, -, fmem⟩ := hbuild (q - 1)
    have hxO₀ : ∀ m, x m ∈ O₀ := by
      intro m
      rw [hO₀']
      exact ⟨⟨σ ^ (m * t), Subgroup.npow_mem_zpowers σ (m * t)⟩, rfl⟩
    have hyO₁ : ∀ m, y m ∈ O₁ := by
      intro m
      rw [hO₁']
      exact ⟨⟨σ ^ (m * t), Subgroup.npow_mem_zpowers σ (m * t)⟩, rfl⟩
    have hxinj : ∀ m₁ < q, ∀ m₂ < q, x m₁ = x m₂ → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ heq
      have heq' : σ ^ ((m₁ * t) % q) • u = σ ^ ((m₂ * t) % q) • u := by
        simpa [x, ← smul_pow_mod_orderOf σ hσ] using heq
      have hmod := hinj_smul u (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) heq'
      exact mul_mod_injOn hq ht0 htq hm₁ hm₂ hmod
    have hyinj : ∀ m₁ < q, ∀ m₂ < q, y m₁ = y m₂ → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ heq
      have heq' : σ ^ ((m₁ * t) % q) • v = σ ^ ((m₂ * t) % q) • v := by
        simpa [y, ← smul_pow_mod_orderOf σ hσ] using heq
      have hmod := hinj_smul v (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) heq'
      exact mul_mod_injOn hq ht0 htq hm₁ hm₂ hmod
    have hnd : (build (q - 1)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro m _
        refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
        intro heq
        simp only [List.mem_singleton] at heq
        exact hdisj.le_bot ⟨heq ▸ hxO₀ m, hyO₁ m⟩
      · rw [List.pairwise_iff_getElem]
        intro m₁ m₂ hm₁ hm₂ hlt
        simp only [List.length_range] at hm₁ hm₂
        simp only [List.getElem_range, Function.onFun, List.disjoint_left]
        intro z hz₁ hz₂
        simp only [seg, List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with hz₂ | hz₂
        · exact hlt.ne (hxinj m₁ (by omega) m₂ (by omega) hz₂)
        · exact hdisj.le_bot ⟨hxO₀ m₁, hz₂ ▸ hyO₁ m₂⟩
        · exact hdisj.le_bot ⟨hz₂ ▸ hxO₀ m₂, hyO₁ m₁⟩
        · exact hlt.ne (hyinj m₁ (by omega) m₂ (by omega) hz₂)
    have hall : ∀ z, z ∈ build (q - 1) := by
      intro z
      rw [fmem]
      have hz : z ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ z
      rcases hz with hz₀ | hz₁
      · rw [hO₀'] at hz₀
        obtain ⟨i, hi, hi_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hz₀
        obtain ⟨m, hm, hm_eq⟩ := exists_mul_mod_eq hq ht0 htq i hi
        refine ⟨m, by omega, Or.inl ?_⟩
        dsimp only [x]
        rw [smul_pow_mod_orderOf σ hσ, hm_eq, hi_eq]
      · rw [hO₁'] at hz₁
        obtain ⟨i, hi, hi_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hz₁
        obtain ⟨m, hm, hm_eq⟩ := exists_mul_mod_eq hq ht0 htq i hi
        refine ⟨m, by omega, Or.inr ?_⟩
        dsimp only [y]
        rw [smul_pow_mod_orderOf σ hσ, hm_eq, hi_eq]
    have hneL : build (q - 1) ≠ [] := by
      intro heq
      have h0 : x 0 ∈ build (q - 1) := (fmem (x 0)).mpr ⟨0, by omega, Or.inl rfl⟩
      rw [heq] at h0
      simp at h0
    exact ham_of_list G (build (q - 1)) hneL fch hnd hall
  · push Not at hcross
    have huniq_u : ∀ y ∈ O₁, G.Adj u y → y = v := by
      intro y hy hadj
      rw [hO₁'] at hy
      obtain ⟨s, hs, rfl⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hy
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp
      · exact absurd hadj (hcross s hs0 hs)
    have huniq_v : ∀ x ∈ O₀, G.Adj v x → x = u := by
      intro x hx hadj
      rw [hO₀'] at hx
      obtain ⟨i, hi, rfl⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hx
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · exfalso
        have hstep : G.Adj u (σ ^ (q - i) • v) := by
          have h1 : G.Adj (σ ^ (q - i) • (σ ^ i • u)) (σ ^ (q - i) • v) :=
            (σ ^ (q - i)).map_adj_iff.mpr hadj.symm
          have heq : q - i + i = q := by omega
          have hsq1 : σ ^ q = 1 := hσ ▸ pow_orderOf_eq_one σ
          rw [← mul_smul, ← pow_add, heq, hsq1, one_smul] at h1
          exact h1
        exact hcross (q - i) (by omega) (by omega) hstep
    have hboth_deg1 : ¬ (∃ x ∈ O₀, G.Adj u x) ∨ ¬ (∃ y ∈ O₁, G.Adj v y) → False := by
      intro hno
      have hcard1 : (G.neighborFinset u).card = 1 := by
        rcases hno with hno₀ | hno₁
        · have hsub : G.neighborFinset u = {v} := by
            ext z
            simp only [mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hzu
              have hz : z ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ z
              rcases hz with hz₀ | hz₁
              · exact absurd ⟨z, hz₀, hzu⟩ hno₀
              · exact huniq_u z hz₁ hzu
            · rintro rfl; exact huv
          rw [hsub, Finset.card_singleton]
        · have hcardv : (G.neighborFinset v).card = 1 := by
            have hsub : G.neighborFinset v = {u} := by
              ext z
              simp only [mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro hzv
                have hz : z ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ z
                rcases hz with hz₀ | hz₁
                · exact huniq_v z hz₀ hzv
                · exact absurd ⟨z, hz₁, hzv⟩ hno₁
              · rintro rfl; exact huv.symm
            rw [hsub, Finset.card_singleton]
          obtain ⟨φ, hφ⟩ := ht u v
          have himg : (G.neighborFinset u).image φ = G.neighborFinset v := by
            ext z
            simp only [Finset.mem_image, mem_neighborFinset]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rw [← hφ, φ.map_adj_iff]
              exact hw
            · intro hz
              refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
              have h1 : G.Adj (φ.symm v) (φ.symm z) := φ.symm.map_adj_iff.mpr hz
              rwa [← hφ, φ.symm_apply_apply] at h1
          rw [← hcardv, ← himg, Finset.card_image_of_injective _ φ.injective]
      have hNu : G.neighborFinset u = {v} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨(mem_neighborFinset G u v).mpr huv, fun z hz => ?_⟩
        exact Finset.card_le_one.mp hcard1.le z hz v ((mem_neighborFinset G u v).mpr huv)
      have hNv : G.neighborFinset v = {u} := by
        obtain ⟨φ, hφ⟩ := ht u v
        have himg : (G.neighborFinset u).image φ = G.neighborFinset v := by
          ext z
          simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨w, hw, rfl⟩; rw [← hφ, φ.map_adj_iff]; exact hw
          · intro hz
            refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
            have h1 : G.Adj (φ.symm v) (φ.symm z) := φ.symm.map_adj_iff.mpr hz
            rwa [← hφ, φ.symm_apply_apply] at h1
        have hcardv : (G.neighborFinset v).card = 1 := by
          rw [← himg, Finset.card_image_of_injective _ φ.injective, hcard1]
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨(mem_neighborFinset G v u).mpr huv.symm, fun z hz => ?_⟩
        exact Finset.card_le_one.mp hcardv.le z hz u ((mem_neighborFinset G v u).mpr huv.symm)
      have hclosed : ∀ x y : V, x ∈ ({u, v} : Set V) → G.Adj x y → y ∈ ({u, v} : Set V) := by
        intro x y hx hxy
        rcases hx with hxu | hxv
        · rw [hxu] at hxy
          have hy : y ∈ G.neighborFinset u := (mem_neighborFinset G u y).mpr hxy
          rw [hNu, Finset.mem_singleton] at hy
          simp [hy]
        · rw [hxv] at hxy
          have hy : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr hxy
          rw [hNv, Finset.mem_singleton] at hy
          simp [hy]
      have hne_u : ∃ w ∈ O₀, w ≠ u := by
        by_contra hcon
        push Not at hcon
        have hsub : O₀ ⊆ {u} := fun w hw => hcon w hw
        have hc1 := Set.ncard_le_ncard hsub
        rw [hO₀, Set.ncard_singleton] at hc1
        omega
      obtain ⟨w, hwO₀, hwu⟩ := hne_u
      obtain ⟨p⟩ := hc.preconnected u w
      have hwuv : w ∈ ({u, v} : Set V) := reach_closed G {u, v} hclosed p (Set.mem_insert u {v})
      rcases hwuv with rfl | rfl
      · exact hwu rfl
      · exact hdisj.le_bot ⟨hwO₀, hvO₁⟩
    have hex_u : ∃ x ∈ O₀, G.Adj u x := by
      by_contra hno
      exact hboth_deg1 (Or.inl hno)
    have hex_v : ∃ y ∈ O₁, G.Adj v y := by
      by_contra hno
      exact hboth_deg1 (Or.inr hno)
    obtain ⟨x', hx'O₀, hux'⟩ := hex_u
    obtain ⟨y', hy'O₁, hvy'⟩ := hex_v
    rw [hO₀'] at hx'O₀
    rw [hO₁'] at hy'O₁
    obtain ⟨c, hcq, hc_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hx'O₀
    obtain ⟨d, hdq, hd_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hy'O₁
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · simp at hc_eq
        exact absurd (hc_eq ▸ hux') (G.loopless.irrefl u)
      · exact hcpos
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp at hd_eq
        exact absurd (hd_eq ▸ hvy') (G.loopless.irrefl v)
      · exact hdpos
    have hadj_c : G.Adj u (σ ^ c • u) := hc_eq ▸ hux'
    have hadj_d : G.Adj v (σ ^ d • v) := hd_eq ▸ hvy'
    let fu : ℕ → V := fun m => σ ^ ((m + 1) * c) • u
    let fv : ℕ → V := fun m => σ ^ (m * d) • v
    let L₀ := (List.range q).map fu
    let L₁ := (List.range q).map fv
    have hL₀_ch : L₀.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [L₀, List.length_map, List.length_range] at hi
      simp only [L₀, List.getElem_map, List.getElem_range, fu]
      have h1 : (i + 1 + 1) * c = (i + 1) * c + c := by ring
      rw [h1, pow_add, mul_smul]
      exact (σ ^ ((i + 1) * c)).map_adj_iff.mpr hadj_c
    have hL₁_ch : L₁.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [L₁, List.length_map, List.length_range] at hi
      simp only [L₁, List.getElem_map, List.getElem_range, fv]
      have h1 : (i + 1) * d = i * d + d := by ring
      rw [h1, pow_add, mul_smul]
      exact (σ ^ (i * d)).map_adj_iff.mpr hadj_d
    have hL₀_last : L₀.getLast? = some u := by
      have hne0 : L₀ ≠ [] := by simp [L₀]; omega
      have hlen0 : 0 < L₀.length := List.length_pos_of_ne_nil hne0
      rw [List.getLast?_eq_some_getLast hne0, List.getLast_eq_getElem hne0]
      congr 1
      have hidx : L₀.length - 1 < L₀.length := Nat.sub_lt hlen0 zero_lt_one
      simp only [L₀, List.length_map, List.length_range] at hidx ⊢
      simp only [List.getElem_map, List.getElem_range, fu]
      have hq1 : q - 1 + 1 = q := by omega
      rw [hq1, pow_mul, ← hσ, pow_orderOf_eq_one, one_pow, one_smul]
    have hL₁_hd : L₁.head? = some v := by
      simp only [L₁]
      rw [show q = (q - 1) + 1 from (by omega), List.range_succ_eq_map, List.map_cons,
        List.head?_cons]
      simp [fv]
    have hch : (L₀ ++ L₁).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hL₀_ch, hL₁_ch, ?_⟩
      intro a ha b hb
      rw [hL₀_last, Option.mem_def, Option.some_inj] at ha
      rw [hL₁_hd, Option.mem_def, Option.some_inj] at hb
      subst ha; subst hb
      exact huv
    have hL₀_nd : L₀.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro m₁ hm₁ m₂ hm₂ heq
      rw [List.mem_range] at hm₁ hm₂
      have heq' : σ ^ (((m₁ + 1) % q * c) % q) • u = σ ^ (((m₂ + 1) % q * c) % q) • u := by
        simpa [fu, ← smul_pow_mod_orderOf σ hσ, Nat.mod_mul_mod] using heq
      have hmod := hinj_smul u (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) heq'
      have h1 := mul_mod_injOn hq hc_pos hcq (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) hmod
      by_cases hm1q : m₁ + 1 = q <;> by_cases hm2q : m₂ + 1 = q
      · omega
      · rw [hm1q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [hm2q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
    have hL₁_nd : L₁.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro m₁ hm₁ m₂ hm₂ heq
      rw [List.mem_range] at hm₁ hm₂
      have heq' : σ ^ ((m₁ * d) % q) • v = σ ^ ((m₂ * d) % q) • v := by
        simpa [fv, ← smul_pow_mod_orderOf σ hσ] using heq
      have hmod := hinj_smul v (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) heq'
      exact mul_mod_injOn hq hd_pos hdq hm₁ hm₂ hmod
    have hnd : (L₀ ++ L₁).Nodup := by
      rw [List.nodup_append]
      refine ⟨hL₀_nd, hL₁_nd, ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [L₀, L₁, List.mem_map, List.mem_range] at ha hb
      obtain ⟨m₀, -, rfl⟩ := ha
      obtain ⟨m₁, -, hm₁⟩ := hb
      have hmem₀ : fu m₀ ∈ O₀ := by
        rw [hO₀']
        exact ⟨⟨σ ^ ((m₀ + 1) * c), Subgroup.npow_mem_zpowers σ _⟩, rfl⟩
      have hmem₁ : fv m₁ ∈ O₁ := by
        rw [hO₁']
        exact ⟨⟨σ ^ (m₁ * d), Subgroup.npow_mem_zpowers σ _⟩, rfl⟩
      exact hdisj.le_bot ⟨hmem₀, hm₁ ▸ hmem₁⟩
    have hall : ∀ z, z ∈ L₀ ++ L₁ := by
      intro z
      rw [List.mem_append]
      have hz : z ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ z
      rcases hz with hz₀ | hz₁
      · left
        rw [hO₀'] at hz₀
        obtain ⟨i, hi, hi_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hz₀
        obtain ⟨k, hk, hk_eq⟩ := exists_mul_mod_eq hq hc_pos hcq i hi
        simp only [L₀, List.mem_map, List.mem_range]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · refine ⟨q - 1, by omega, ?_⟩
          simp only [fu]
          rw [smul_pow_mod_orderOf σ hσ]
          have h0 : (q - 1 + 1) * c = q * c := by rw [show q - 1 + 1 = q by omega]
          simp only [zero_mul, Nat.zero_mod] at hk_eq
          rw [h0, Nat.mul_mod_right, hk_eq, hi_eq]
        · refine ⟨k - 1, by omega, ?_⟩
          simp only [fu]
          rw [smul_pow_mod_orderOf σ hσ]
          have h1 : k - 1 + 1 = k := by omega
          rw [h1, hk_eq, hi_eq]
      · right
        rw [hO₁'] at hz₁
        obtain ⟨i, hi, hi_eq⟩ := exists_pow_lt_of_mem_zpowers_orbit σ hq.pos hσ hz₁
        obtain ⟨m, hm, hm_eq⟩ := exists_mul_mod_eq hq hd_pos hdq i hi
        simp only [L₁, List.mem_map, List.mem_range]
        exact ⟨m, hm, by simp only [fv]; rw [smul_pow_mod_orderOf σ hσ, hm_eq, hi_eq]⟩
    have hneL : L₀ ++ L₁ ≠ [] := by simp [L₀]; omega
    exact ham_of_list G (L₀ ++ L₁) hneL hch hnd hall

private noncomputable def restrictHom {G : SimpleGraph V} (P : Subgroup (G ≃g G)) (O : Set V)
    (hO : ∀ g ∈ P, ∀ x ∈ O, g • x ∈ O) : P →* Equiv.Perm O where
  toFun g :=
    { toFun := fun x => ⟨g.1 • x.1, hO g.1 g.2 x.1 x.2⟩
      invFun := fun x => ⟨g.1⁻¹ • x.1, hO g.1⁻¹ (P.inv_mem g.2) x.1 x.2⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul g.1 x.1)
      right_inv := fun x => Subtype.ext (smul_inv_smul g.1 x.1) }
  map_one' := by ext x; simp
  map_mul' := fun g h => by ext x; simp [mul_smul]

private lemma ker_nontrivial_of_card_sq [Fintype V] (G : SimpleGraph V) {q : ℕ} (hq : q.Prime)
    (P : Subgroup (G ≃g G)) (hP : Nat.card P = q ^ 2) (O : Set V) (hOcard : O.ncard = q)
    (hO : ∀ g ∈ P, ∀ x ∈ O, g • x ∈ O) :
    ∃ g ∈ (restrictHom P O hO).ker, g ≠ 1 := by
  classical
  have := autFinite G
  set φ := restrictHom P O hO
  have hker : Nat.card φ.ker * Nat.card φ.range = q ^ 2 := by
    rw [← hP]
    have heq := Subgroup.card_mul_index φ.ker
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    have hidx : φ.ker.index = Nat.card (P ⧸ φ.ker) := by
      rw [Subgroup.index_eq_card]
    rw [← hidx, mul_comm, Subgroup.index_mul_card]
  have hrange_dvd_perm : Nat.card φ.range ∣ Nat.factorial q := by
    have h1 : Nat.card φ.range ∣ Nat.card (Equiv.Perm O) := Subgroup.card_subgroup_dvd_card _
    have h2 : Nat.card (Equiv.Perm O) = Nat.factorial q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
      change Nat.factorial O.ncard = Nat.factorial q
      rw [hOcard]
    exact h2 ▸ h1
  have hrange_dvd_sq : Nat.card φ.range ∣ q ^ 2 := ⟨Nat.card φ.ker, by rw [mul_comm, hker]⟩
  have hrange_ne : Nat.card φ.range ≠ q ^ 2 := by
    intro heq
    rw [heq] at hrange_dvd_perm
    exact not_sq_dvd_factorial hq hrange_dvd_perm
  have hrange_le : Nat.card φ.range ≤ q := by
    rcases (Nat.dvd_prime_pow hq).mp hrange_dvd_sq with ⟨j, hj, hj_eq⟩
    have hjlt : j < 2 := by
      by_contra hge
      have : j = 2 := by omega
      subst this
      exact hrange_ne hj_eq
    have hj1 : j ≤ 1 := by omega
    calc Nat.card φ.range = q ^ j := hj_eq
      _ ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hj1
      _ = q := pow_one q
  have hker_gt : 1 < Nat.card φ.ker := by
    have hpos : 0 < Nat.card φ.range := Nat.card_pos
    nlinarith [hq.two_le]
  have : Fintype φ.ker := Fintype.ofFinite _
  have hnt : Nontrivial φ.ker := Fintype.one_lt_card_iff_nontrivial.mp (by
    rwa [← Nat.card_eq_fintype_card])
  obtain ⟨⟨g, hg⟩, hne⟩ := @exists_ne _ hnt 1
  exact ⟨g, hg, fun h => hne (Subtype.ext h)⟩

private lemma exists_interleaved_chain [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (O₀ O₁ : Set V) (hdisj : Disjoint O₀ O₁) (hcomp : ∀ x ∈ O₀, ∀ y ∈ O₁, G.Adj x y) :
    ∀ (l₀ l₁ : List V), l₀.length = l₁.length → (∀ x ∈ l₀, x ∈ O₀) → (∀ y ∈ l₁, y ∈ O₁) →
      l₀.Nodup → l₁.Nodup →
      ∃ L : List V, L.IsChain G.Adj ∧ L.Nodup ∧ (L = [] ∨ ∃ c cs, L = c :: cs ∧ c ∈ O₀) ∧
        (∀ z, z ∈ L ↔ z ∈ l₀ ∨ z ∈ l₁)
  | [], [], _, _, _, _, _ =>
    ⟨[], List.isChain_nil, List.nodup_nil, Or.inl rfl, by simp⟩
  | a :: as, b :: bs, hlen, haO₀, hbO₁, hnda, hndb => by
    simp only [List.length_cons, Nat.succ_inj] at hlen
    have ha : a ∈ O₀ := haO₀ a List.mem_cons_self
    have hb : b ∈ O₁ := hbO₁ b List.mem_cons_self
    obtain ⟨L', hch', hnd', hhd', hmem'⟩ := exists_interleaved_chain G O₀ O₁ hdisj hcomp as bs hlen
      (fun x hx => haO₀ x (List.mem_cons_of_mem a hx))
      (fun y hy => hbO₁ y (List.mem_cons_of_mem b hy))
      (List.nodup_cons.mp hnda).2 (List.nodup_cons.mp hndb).2
    refine ⟨a :: b :: L', ?_, ?_, Or.inr ⟨a, b :: L', rfl, ha⟩, ?_⟩
    · refine List.IsChain.cons_cons (hcomp a ha b hb) ?_
      rcases hhd' with rfl | ⟨c, cs, rfl, hcO₀⟩
      · exact List.isChain_singleton b
      · exact List.IsChain.cons_cons (hcomp c hcO₀ b hb).symm hch'
    · have ha_notin : a ∉ b :: L' := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hL'
        · exact hdisj.le_bot ⟨ha, hb⟩
        · rcases (hmem' a).mp hL' with has | hbs
          · exact (List.nodup_cons.mp hnda).1 has
          · exact hdisj.le_bot ⟨ha, hbO₁ a (List.mem_cons_of_mem b hbs)⟩
      have hb_notin : b ∉ L' := by
        intro hL'
        rcases (hmem' b).mp hL' with has | hbs
        · exact hdisj.le_bot ⟨haO₀ b (List.mem_cons_of_mem a has), hb⟩
        · exact (List.nodup_cons.mp hndb).1 hbs
      exact List.nodup_cons.mpr ⟨ha_notin, List.nodup_cons.mpr ⟨hb_notin, hnd'⟩⟩
    · intro z
      rw [List.mem_cons, List.mem_cons, hmem']
      simp only [List.mem_cons]
      tauto

private lemma case_sq_dvd [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hcard : Fintype.card V = 2 * q)
    (hc : G.Connected) (hdvd2 : q ^ 2 ∣ Nat.card (G ≃g G)) :
    HasHamiltonianPath G := by
  classical
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have := autFinite G
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q (G ≃g G)))
  obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
  have hP_card : Nat.card (P : Subgroup (G ≃g G)) = q ^ 2 := by
    have hq2_dvd_P : q ^ 2 ∣ Nat.card (P : Subgroup (G ≃g G)) := by
      have hcop : Nat.Coprime (q ^ 2) (P : Subgroup (G ≃g G)).index :=
        Nat.Coprime.pow_left 2 ((hq.coprime_iff_not_dvd).mpr P.not_dvd_index)
      have hmul : Nat.card (P : Subgroup (G ≃g G)) * (P : Subgroup (G ≃g G)).index =
          Nat.card (G ≃g G) := Subgroup.card_mul_index _
      exact hcop.dvd_of_dvd_mul_right (hmul.symm ▸ hdvd2)
    have hG_dvd_perm : Nat.card (G ≃g G) ∣ Nat.factorial (2 * q) := by
      let toPerm : (G ≃g G) →* Equiv.Perm V :=
        { toFun := fun φ => (φ : V ≃ V)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective toPerm := fun _ _ h =>
        RelIso.ext (fun x => congrArg (fun e : Equiv.Perm V => e x) h)
      have hcard_range : Nat.card toPerm.range = Nat.card (G ≃g G) :=
        Nat.card_congr (Equiv.ofInjective toPerm hinj).symm
      have hdvd_perm : Nat.card toPerm.range ∣ Nat.card (Equiv.Perm V) :=
        Subgroup.card_subgroup_dvd_card _
      have hcard_perm : Nat.card (Equiv.Perm V) = Nat.factorial (2 * q) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcard]
      rw [hcard_range, hcard_perm] at hdvd_perm
      exact hdvd_perm
    have hP_dvd_fac : Nat.card (P : Subgroup (G ≃g G)) ∣ Nat.factorial (2 * q) :=
      dvd_trans (Subgroup.card_subgroup_dvd_card _) hG_dvd_perm
    have hnot3 : ¬ q ^ 3 ∣ q ^ a := by
      rw [← ha]
      exact fun h => not_cube_dvd_two_mul_factorial hq hq2 (dvd_trans h hP_dvd_fac)
    have ha3 : a < 3 := by
      by_contra hge
      exact hnot3 (Nat.pow_dvd_pow q (by omega))
    have ha2 : 2 ≤ a := by
      rw [ha] at hq2_dvd_P
      by_contra hlt
      have hle : q ^ a ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos (by omega)
      have hle2 := Nat.le_of_dvd (pow_pos hq.pos a) hq2_dvd_P
      rw [pow_one] at hle
      nlinarith [hq.two_le]
    obtain rfl : a = 2 := by omega
    exact ha
  have horb_sizes : ∀ v : V,
      (MulAction.orbit (P : Subgroup (G ≃g G)) v).ncard = 1 ∨
      (MulAction.orbit (P : Subgroup (G ≃g G)) v).ncard = q := by
    intro v
    obtain ⟨j, hj⟩ := orbit_ppow G hq (P : Subgroup (G ≃g G)) 2 hP_card _ le_rfl v
    have hle : (MulAction.orbit (P : Subgroup (G ≃g G)) v).ncard ≤ 2 * q := by
      calc (MulAction.orbit (P : Subgroup (G ≃g G)) v).ncard
          ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = 2 * q := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
    have hj2 : j < 2 := by
      by_contra hge
      have : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos (by omega)
      rw [← hj] at this
      nlinarith
    interval_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (by simpa using hj)
  have hex₀ : ∃ u₀ : V, (MulAction.orbit (P : Subgroup (G ≃g G)) u₀).ncard = q := by
    by_contra hno
    push Not at hno
    have hall1 : ∀ v : V, (MulAction.orbit (P : Subgroup (G ≃g G)) v).ncard = 1 := by
      intro v
      rcases horb_sizes v with h1 | hq'
      · exact h1
      · exact absurd hq' (hno v)
    have hfix : ∀ g ∈ (P : Subgroup (G ≃g G)), ∀ v : V, g • v = v := by
      intro g hg v
      have hmem : g • v ∈ MulAction.orbit (P : Subgroup (G ≃g G)) v := ⟨⟨g, hg⟩, rfl⟩
      have hv : v ∈ MulAction.orbit (P : Subgroup (G ≃g G)) v := MulAction.mem_orbit_self v
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hall1 v)
      rw [hw] at hmem hv
      exact hmem.trans hv.symm
    have hP1 : ∀ g ∈ (P : Subgroup (G ≃g G)), g = 1 := fun g hg => RelIso.ext (hfix g hg)
    have : Fintype (P : Subgroup (G ≃g G)) := Fintype.ofFinite _
    have hle1 : Nat.card (P : Subgroup (G ≃g G)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
      intro a b
      exact Subtype.ext ((hP1 a.1 a.2).trans (hP1 b.1 b.2).symm)
    rw [hP_card] at hle1
    nlinarith [hq.two_le]
  obtain ⟨u₀, hO₀⟩ := hex₀
  set O₀ := MulAction.orbit (P : Subgroup (G ≃g G)) u₀
  have hexu₁ : ∃ u₁ : V, u₁ ∉ O₀ := by
    by_contra hall
    push Not at hall
    have heq : O₀ = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hc1 := congrArg Set.ncard heq
    rw [hO₀, Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hc1
    omega
  obtain ⟨u₁, hu₁⟩ := hexu₁
  set O₁ := MulAction.orbit (P : Subgroup (G ≃g G)) u₁
  have hdisj : Disjoint O₀ O₁ := disjoint_orbits (P : Subgroup (G ≃g G)) hu₁
  have hO₁ : O₁.ncard = q := by
    rcases horb_sizes u₁ with h1 | hq'
    · exfalso
      have hO₁_eq : O₁ = {u₁} := by
        obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h1
        have hu₁O₁ : u₁ ∈ MulAction.orbit (P : Subgroup (G ≃g G)) u₁ := MulAction.mem_orbit_self u₁
        rw [hw, Set.mem_singleton_iff] at hu₁O₁
        change MulAction.orbit (P : Subgroup (G ≃g G)) u₁ = {u₁}
        rw [hw, hu₁O₁]
      have hfix_out : ∀ w : V, w ∉ O₀ → (MulAction.orbit (P : Subgroup (G ≃g G)) w).ncard = 1 := by
        intro w hwO₀
        by_cases hwu₁ : w = u₁
        · subst hwu₁; exact h1
        · rcases horb_sizes w with hw1 | hwq
          · exact hw1
          · exfalso
            have hsub : MulAction.orbit (P : Subgroup (G ≃g G)) w ⊆ (Set.univ \ O₀) \ {u₁} := by
              intro z hz
              refine ⟨⟨Set.mem_univ z, fun hzO₀ => ?_⟩, fun hzu₁ => ?_⟩
              · have hdisj' := disjoint_orbits (P : Subgroup (G ≃g G)) hwO₀
                exact hdisj'.le_bot ⟨hzO₀, hz⟩
              · rw [Set.mem_singleton_iff] at hzu₁
                have hu₁' : w ∈ O₁ := by
                  obtain ⟨⟨g, hg⟩, hgw⟩ := hz
                  refine ⟨⟨g⁻¹, P.inv_mem hg⟩, ?_⟩
                  change g⁻¹ • u₁ = w
                  change g • w = z at hgw
                  rw [← hzu₁, ← hgw, inv_smul_smul]
                rw [hO₁_eq, Set.mem_singleton_iff] at hu₁'
                exact hwu₁ hu₁'
            have hle := Set.ncard_le_ncard hsub
            have hdiff : ((Set.univ \ O₀) \ {u₁} : Set V).ncard = q - 1 := by
              have hsub1 : O₀ ⊆ Set.univ := Set.subset_univ O₀
              have hcard1 : (Set.univ \ O₀ : Set V).ncard = q := by
                rw [Set.ncard_sdiff hsub1, Set.ncard_univ, Nat.card_eq_fintype_card, hcard, hO₀]
                omega
              have hsub2 : ({u₁} : Set V) ⊆ Set.univ \ O₀ := by
                intro z hz
                rw [Set.mem_singleton_iff] at hz
                subst hz
                exact ⟨Set.mem_univ _, hu₁⟩
              rw [Set.ncard_sdiff hsub2, hcard1, Set.ncard_singleton]
            rw [hwq, hdiff] at hle
            omega
      have hP_inv₀ : ∀ g ∈ (P : Subgroup (G ≃g G)), ∀ x ∈ O₀, g • x ∈ O₀ := by
        rintro g hg x ⟨⟨h, hh⟩, rfl⟩
        exact ⟨⟨g * h, P.mul_mem hg hh⟩, mul_smul g h u₀⟩
      let φ := restrictHom (P : Subgroup (G ≃g G)) O₀ hP_inv₀
      have hinjφ : Function.Injective φ := by
        intro g₁ g₂ heq
        apply Subtype.ext
        apply RelIso.ext
        intro w
        by_cases hwO₀ : w ∈ O₀
        · have h1 := congrArg (fun e : Equiv.Perm O₀ => (e ⟨w, hwO₀⟩).1) heq
          exact h1
        · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hfix_out w hwO₀)
          have hmem₀ : w ∈ MulAction.orbit (P : Subgroup (G ≃g G)) w :=
            MulAction.mem_orbit_self w
          have hmem₁ : g₁.1 • w ∈ MulAction.orbit (P : Subgroup (G ≃g G)) w := ⟨g₁, rfl⟩
          have hmem₂ : g₂.1 • w ∈ MulAction.orbit (P : Subgroup (G ≃g G)) w := ⟨g₂, rfl⟩
          rw [hz, Set.mem_singleton_iff] at hmem₀ hmem₁ hmem₂
          change g₁.1 • w = g₂.1 • w
          rw [hmem₁, hmem₂]
      have hdvd_fac : Nat.card (P : Subgroup (G ≃g G)) ∣ Nat.factorial q := by
        have h1 : Nat.card (P : Subgroup (G ≃g G)) = Nat.card φ.range :=
          Nat.card_congr (Equiv.ofInjective φ hinjφ)
        have h2 : Nat.card φ.range ∣ Nat.card (Equiv.Perm O₀) :=
          Subgroup.card_subgroup_dvd_card _
        have h3 : Nat.card (Equiv.Perm O₀) = Nat.factorial q := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
          change Nat.factorial O₀.ncard = Nat.factorial q
          rw [hO₀]
        exact h1.symm ▸ h3 ▸ h2
      rw [hP_card] at hdvd_fac
      exact not_sq_dvd_factorial hq hdvd_fac
    · exact hq'
  have huniv : O₀ ∪ O₁ = Set.univ := union_eq_univ_of_ncard hcard hdisj hO₀ hO₁
  have hP_inv₀ : ∀ g ∈ (P : Subgroup (G ≃g G)), ∀ x ∈ O₀, g • x ∈ O₀ := by
    rintro g hg x ⟨⟨h, hh⟩, rfl⟩
    exact ⟨⟨g * h, P.mul_mem hg hh⟩, mul_smul g h u₀⟩
  have hP_inv₁ : ∀ g ∈ (P : Subgroup (G ≃g G)), ∀ y ∈ O₁, g • y ∈ O₁ := by
    rintro g hg y ⟨⟨h, hh⟩, rfl⟩
    exact ⟨⟨g * h, P.mul_mem hg hh⟩, mul_smul g h u₁⟩
  obtain ⟨g₀, hg₀_ker, hg₀_ne⟩ := ker_nontrivial_of_card_sq G hq P hP_card O₀ hO₀ hP_inv₀
  obtain ⟨g₁, hg₁_ker, hg₁_ne⟩ := ker_nontrivial_of_card_sq G hq P hP_card O₁ hO₁ hP_inv₁
  set K₀ := (restrictHom (P : Subgroup (G ≃g G)) O₀ hP_inv₀).ker
  set K₁ := (restrictHom (P : Subgroup (G ≃g G)) O₁ hP_inv₁).ker
  have hg₀_fix : ∀ x ∈ O₀, g₀.1 • x = x := by
    intro x hx
    have h1 := congrArg (fun e : Equiv.Perm O₀ => (e ⟨x, hx⟩).1) hg₀_ker
    exact h1
  have hg₁_fix : ∀ y ∈ O₁, g₁.1 • y = y := by
    intro y hy
    have h1 := congrArg (fun e : Equiv.Perm O₁ => (e ⟨y, hy⟩).1) hg₁_ker
    exact h1
  have hex_move₁ : ∃ v₁ ∈ O₁, g₀.1 • v₁ ≠ v₁ := by
    by_contra hno
    push Not at hno
    apply hg₀_ne
    apply Subtype.ext
    apply RelIso.ext
    intro w
    have hw : w ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ w
    rcases hw with hw₀ | hw₁
    · exact hg₀_fix w hw₀
    · exact hno w hw₁
  have hex_move₀ : ∃ v₀ ∈ O₀, g₁.1 • v₀ ≠ v₀ := by
    by_contra hno
    push Not at hno
    apply hg₁_ne
    apply Subtype.ext
    apply RelIso.ext
    intro w
    have hw : w ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ w
    rcases hw with hw₀ | hw₁
    · exact hno w hw₀
    · exact hg₁_fix w hw₁
  obtain ⟨v₁, hv₁O₁, hv₁_move⟩ := hex_move₁
  obtain ⟨v₀, hv₀O₀, hv₀_move⟩ := hex_move₀
  let K₀' := K₀.map (P : Subgroup (G ≃g G)).subtype
  let K₁' := K₁.map (P : Subgroup (G ≃g G)).subtype
  have hK₀'_trans : ∀ y₁ ∈ O₁, ∀ y₂ ∈ O₁, ∃ h ∈ K₀', h • y₁ = y₂ := by
    have hK₀'le : K₀' ≤ (P : Subgroup (G ≃g G)) := Subgroup.map_subtype_le K₀
    obtain ⟨j, hj⟩ := orbit_ppow G hq (P : Subgroup (G ≃g G)) 2 hP_card K₀' hK₀'le v₁
    have horb_sub : MulAction.orbit K₀' v₁ ⊆ O₁ := by
      intro y hy
      have hyP := orbit_mono G hK₀'le v₁ hy
      have hO₁eq : MulAction.orbit (P : Subgroup (G ≃g G)) v₁ = O₁ := MulAction.orbit_eq_iff.mpr hv₁O₁
      exact hO₁eq ▸ hyP
    have h2le : 2 ≤ (MulAction.orbit K₀' v₁).ncard := by
      have hsub : ({v₁, g₀.1 • v₁} : Set V) ⊆ MulAction.orbit K₀' v₁ := by
        intro z hz
        rcases hz with rfl | rfl
        · exact MulAction.mem_orbit_self _
        · exact ⟨⟨g₀.1, ⟨g₀, hg₀_ker, rfl⟩⟩, rfl⟩
      have h := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair (Ne.symm hv₁_move)] at h
    have hle_q : (MulAction.orbit K₀' v₁).ncard ≤ q := by
      have h := Set.ncard_le_ncard horb_sub
      rwa [hO₁] at h
    have hj1 : j = 1 := by
      by_contra hne
      rcases Nat.lt_trichotomy j 1 with hj0 | h_abs | hj2
      · obtain rfl : j = 0 := by omega
        rw [pow_zero] at hj
        omega
      · exact hne h_abs
      · have hle : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj2
        rw [← hj] at hle
        nlinarith
    have horb_eq : MulAction.orbit K₀' v₁ = O₁ := by
      apply Set.eq_of_subset_of_ncard_le horb_sub
      rw [hO₁, hj, hj1, pow_one]
    intro y₁ hy₁ y₂ hy₂
    rw [← horb_eq] at hy₁ hy₂
    obtain ⟨⟨h₁, hh₁_mem⟩, hh₁⟩ := hy₁
    obtain ⟨⟨h₂, hh₂_mem⟩, hh₂⟩ := hy₂
    refine ⟨h₂ * h₁⁻¹, K₀'.mul_mem hh₂_mem (K₀'.inv_mem hh₁_mem), ?_⟩
    change h₁ • v₁ = y₁ at hh₁
    change h₂ • v₁ = y₂ at hh₂
    rw [mul_smul, ← hh₁, inv_smul_smul, hh₂]
  have hK₁'_trans : ∀ x₁ ∈ O₀, ∀ x₂ ∈ O₀, ∃ h ∈ K₁', h • x₁ = x₂ := by
    have hK₁'le : K₁' ≤ (P : Subgroup (G ≃g G)) := Subgroup.map_subtype_le K₁
    obtain ⟨j, hj⟩ := orbit_ppow G hq (P : Subgroup (G ≃g G)) 2 hP_card K₁' hK₁'le v₀
    have horb_sub : MulAction.orbit K₁' v₀ ⊆ O₀ := by
      intro x hx
      have hxP := orbit_mono G hK₁'le v₀ hx
      have hO₀eq : MulAction.orbit (P : Subgroup (G ≃g G)) v₀ = O₀ := MulAction.orbit_eq_iff.mpr hv₀O₀
      exact hO₀eq ▸ hxP
    have h2le : 2 ≤ (MulAction.orbit K₁' v₀).ncard := by
      have hsub : ({v₀, g₁.1 • v₀} : Set V) ⊆ MulAction.orbit K₁' v₀ := by
        intro z hz
        rcases hz with rfl | rfl
        · exact MulAction.mem_orbit_self _
        · exact ⟨⟨g₁.1, ⟨g₁, hg₁_ker, rfl⟩⟩, rfl⟩
      have h := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair (Ne.symm hv₀_move)] at h
    have hle_q : (MulAction.orbit K₁' v₀).ncard ≤ q := by
      have h := Set.ncard_le_ncard horb_sub
      rwa [hO₀] at h
    have hj1 : j = 1 := by
      by_contra hne
      rcases Nat.lt_trichotomy j 1 with hj0 | h_abs | hj2
      · obtain rfl : j = 0 := by omega
        rw [pow_zero] at hj
        omega
      · exact hne h_abs
      · have hle : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj2
        rw [← hj] at hle
        nlinarith
    have horb_eq : MulAction.orbit K₁' v₀ = O₀ := by
      apply Set.eq_of_subset_of_ncard_le horb_sub
      rw [hO₀, hj, hj1, pow_one]
    intro x₁ hx₁ x₂ hx₂
    rw [← horb_eq] at hx₁ hx₂
    obtain ⟨⟨h₁, hh₁_mem⟩, hh₁⟩ := hx₁
    obtain ⟨⟨h₂, hh₂_mem⟩, hh₂⟩ := hx₂
    refine ⟨h₂ * h₁⁻¹, K₁'.mul_mem hh₂_mem (K₁'.inv_mem hh₁_mem), ?_⟩
    change h₁ • v₀ = x₁ at hh₁
    change h₂ • v₀ = x₂ at hh₂
    rw [mul_smul, ← hh₁, inv_smul_smul, hh₂]
  obtain ⟨u, huO₀, v, hvO₁, huv⟩ := connected_bridge G hc O₀ O₁ hdisj huniv
    ⟨u₀, MulAction.mem_orbit_self u₀⟩ ⟨u₁, MulAction.mem_orbit_self u₁⟩
  have hcomp : ∀ x ∈ O₀, ∀ y ∈ O₁, G.Adj x y := by
    intro x hx y hy
    obtain ⟨k₀, hk₀, hky⟩ := hK₀'_trans v hvO₁ y hy
    obtain ⟨g, hgK₀, rfl⟩ := hk₀
    have hgu : g.1 • u = u := by
      have h1 := congrArg (fun e : Equiv.Perm O₀ => (e ⟨u, huO₀⟩).1) hgK₀
      exact h1
    have huy : G.Adj u y := by
      rw [← hgu, ← hky]
      exact g.1.map_adj_iff.mpr huv
    obtain ⟨k₁, hk₁, hkx⟩ := hK₁'_trans u huO₀ x hx
    obtain ⟨h, hhK₁, rfl⟩ := hk₁
    have hhy : h.1 • y = y := by
      have h1 := congrArg (fun e : Equiv.Perm O₁ => (e ⟨y, hy⟩).1) hhK₁
      exact h1
    rw [← hkx, ← hhy]
    exact h.1.map_adj_iff.mpr huy
  set l₀ := O₀.toFinset.toList
  set l₁ := O₁.toFinset.toList
  have hl₀_len : l₀.length = q := by
    simp [l₀, Set.ncard_eq_toFinset_card'] at hO₀ ⊢
    exact hO₀
  have hl₁_len : l₁.length = q := by
    simp [l₁, Set.ncard_eq_toFinset_card'] at hO₁ ⊢
    exact hO₁
  obtain ⟨L, hch, hnd, -, hmem⟩ := exists_interleaved_chain G O₀ O₁ hdisj hcomp l₀ l₁
    (hl₀_len.trans hl₁_len.symm)
    (fun x hx => by simpa [l₀] using hx)
    (fun y hy => by simpa [l₁] using hy)
    (Finset.nodup_toList _) (Finset.nodup_toList _)
  have hneL : L ≠ [] := by
    intro heq
    have hu_in : u ∈ L := (hmem u).mpr (Or.inl (by simpa [l₀] using huO₀))
    rw [heq] at hu_in
    simp at hu_in
  have hall : ∀ z, z ∈ L := by
    intro z
    rw [hmem]
    have hz : z ∈ O₀ ∪ O₁ := huniv.symm ▸ Set.mem_univ z
    rcases hz with hz₀ | hz₁
    · exact Or.inl (by simpa [l₀] using hz₀)
    · exact Or.inr (by simpa [l₁] using hz₁)
  exact ham_of_list G L hneL hch hnd hall

end OMA.Alspach2q

theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R1_H1_R1.H1 := by
  intro V _ _ G _ hcard hc ht _
  obtain ⟨q, hq, hq2, hV⟩ := hcard
  have := OMA.R_LovaszConjecture_lovasz_conjecture_R1.autFinite G
  by_cases hdvd2 : q ^ 2 ∣ Nat.card (G ≃g G)
  · exact OMA.Alspach2q.case_sq_dvd G hq hq2 hV hc hdvd2
  · exact OMA.Alspach2q.case_not_sq_dvd G hq hq2 hV hc ht hdvd2
