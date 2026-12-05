import OMAReductions.R_mo_104415_R1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Reduction of mo-104415.R1.H2 to coprime-basis factorization and signed-lift encoding

We reduce `OMA.R_mo_104415_R1.H2` to two independent subcubic word-RAM tasks:
- `H1`: computing a pairwise-coprime support factorization of the positive edge
  weights of a polynomially bounded undirected graph.
- `H2`: encoding the signed-lift graph determined by a bounded support matrix
  into the flat edge-list memory layout.

This reduction proves the complete signed-lift combinatorics (edge-count bound
via the factorial estimate, vertex-label range bound, and exact signed triangle
sum identity) and the universal three-stage word-RAM compiler and simulator
composing `H1`, `H2`, and any supplied inner program `(p, b)`.
-/

namespace OMA.R_mo_104415_R1_H2_R1

open OMA.S_mo_104415

/-- Subcubic word-RAM coprime-basis factorization of the positive edge weights.
Outputs `n` followed by row-major blocks: `0` for a missing edge (`w i j = 0`),
or `L.length + 1` followed by the elements of `L = fac n w i j` when `0 < w i j`. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ (fac : (n : ℕ) → (Fin n → Fin n → ℕ) → Fin n → Fin n → List ℕ)
    (q : List Instr) (d A : ℕ), C + 4 ≤ d ∧
    ∀ (n : ℕ) (w : Fin n → Fin n → ℕ), ValidInput C w →
      (∀ i j, fac n w i j = fac n w j i) ∧
      (∀ i j, w i j = 0 → fac n w i j = []) ∧
      (∀ i j, (fac n w i j).Nodup) ∧
      (∀ i j g, g ∈ fac n w i j → 2 ≤ g) ∧
      (∀ i1 j1 i2 j2 g1 g2,
        g1 ∈ fac n w i1 j1 → g2 ∈ fac n w i2 j2 → g1 ≠ g2 → g1.Coprime g2) ∧
      (∀ i j, 0 < w i j → (fac n w i j).prod ∣ w i j) ∧
      (∀ i j p, 0 < w i j → p.Prime → p ∣ w i j → ∃ g ∈ fac n w i j, p ∣ g) ∧
      ∃ u : ℕ, u ^ 100 ≤ A * (n + 2) ^ 299 ∧
        let out := run q d n w u
        let enc := n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
          if w i j = 0 then [0] else ((fac n w i j).length + 1) :: fac n w i j))
        out.halted = true ∧ ∀ a : ℕ, out.mem (out.reg 0 + a) = enc.getD a 0

/-- Subcubic word-RAM signed-lift encoder. Given a symmetric loopless matrix of
bounded factor lists encoded in memory, computes the canonical oriented signed
edge list `lift n F` and writes `n :: E.length :: E.flatMap ...` at offset `reg 0`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ (lift : (n : ℕ) → (Fin n → Fin n → Option (List ℕ)) → List (ℕ × ℕ))
    (q : List Instr) (d A : ℕ), C + 4 ≤ d ∧
    ∀ (n : ℕ) (F : Fin n → Fin n → Option (List ℕ)),
      ((∀ i, F i i = none) ∧ (∀ i j, F i j = F j i) ∧
        (∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)) →
      let E := lift n F
      (E.Nodup ∧ (∀ e ∈ E, e.1 < e.2) ∧
        ∃ (V : Finset (Fin n × Finset ℕ)) (lbl : Fin n × Finset ℕ → ℕ),
          (∀ i A, (i, A) ∈ V ↔ ∃ j L, F i j = some L ∧ A ⊆ L.toFinset) ∧
          (∀ v1 ∈ V, ∀ v2 ∈ V, lbl v1 = lbl v2 → v1 = v2) ∧
          (∀ v ∈ V, lbl v % 2 = v.2.card % 2 ∧ lbl v < 2 * V.card) ∧
          (∀ u v, (u, v) ∈ E ↔ u < v ∧
            ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
              lbl (i, A) = u ∧ lbl (j, B) = v)) ∧
      ∃ u : ℕ, u ^ 100 ≤ A * (n + 2) ^ 299 ∧
        let enc := n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
          match F i j with | none => [0] | some L => (L.length + 1) :: L))
        let start : Config := ⟨0, fun _ => 0, fun a => enc.getD a 0, false⟩
        let out := (step q (2 ^ (d * ((n + 2).log2 + 1))))^[u] start
        let data := n :: E.length :: E.flatMap (fun e => [e.1, e.2])
        out.halted = true ∧ ∀ a : ℕ, out.mem (out.reg 0 + a) = data.getD a 0

/-! ### Part 1: Elementary arithmetic and factorial bounds -/

lemma factorial_le_finset_prod (s : Finset ℕ) (hs : ∀ g ∈ s, 2 ≤ g) :
    (s.card + 1).factorial ≤ ∏ g ∈ s, g := by
  induction hcard : s.card generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 2 m := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hs x hx, Finset.le_max' s x hx⟩
    have hm_ge : k + 2 ≤ m := by
      have hc : s.card ≤ (Finset.Icc 2 m).card := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at hc
      have hm2 : 2 ≤ m := hs m hm_mem
      omega
    have hcard_erase : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hih : (k + 1).factorial ≤ ∏ g ∈ s.erase m, g :=
      ih (s.erase m) (fun g hg => hs g (Finset.mem_of_mem_erase hg)) hcard_erase
    calc
      (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
      _ ≤ m * ∏ g ∈ s.erase m, g := Nat.mul_le_mul hm_ge hih
      _ = ∏ g ∈ s, g := Finset.mul_prod_erase s id hm_mem

lemma factorial_le_list_prod (L : List ℕ) (hnd : L.Nodup) (h2 : ∀ g ∈ L, 2 ≤ g) :
    (L.length + 1).factorial ≤ L.prod := by
  have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have h2' : ∀ g ∈ L.toFinset, 2 ≤ g := fun g hg => h2 g (List.mem_toFinset.mp hg)
  have hprod : ∏ g ∈ L.toFinset, g = L.prod := by
    simpa using List.prod_toFinset (f := id) hnd
  rw [← h1, ← hprod]
  exact factorial_le_finset_prod L.toFinset h2'

lemma two_pow_le_factorial (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

lemma pow_le_factorial_of_ge (a k : ℕ) (h : 2 * a ≤ k) :
    a ^ (k + 1 - a) ≤ (k + 1).factorial := by
  have hfact : ∀ m : ℕ, a ^ m ≤ (a + m).factorial := by
    intro m
    induction m with
    | zero => simpa using Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero a)
    | succ m ih =>
      rw [pow_succ', Nat.add_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have heq : a + (k + 1 - a) = k + 1 := by omega
  simpa [heq] using hfact (k + 1 - a)

lemma four_pow_100_le (C k n : ℕ) (hfact : (k + 1).factorial ≤ (n + 2) ^ C) :
    (4 ^ k) ^ 100 ≤ 4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2) := by
  set a := 2 ^ (400 * C + 1)
  set K0 := 2 * a
  by_cases hk : k ≤ K0
  · have h1 : (4 ^ k) ^ 100 ≤ 4 ^ (100 * K0) := by
      rw [← pow_mul, mul_comm k 100]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 100 hk)
    calc
      (4 ^ k) ^ 100 ≤ 4 ^ (100 * K0) * 1 := by simpa using h1
      _ ≤ 4 ^ (100 * K0) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  · push Not at hk
    have h2a : 2 * a ≤ k := by omega
    have hpow : a ^ (k + 1 - a) ≤ (k + 1).factorial := pow_le_factorial_of_ge a k h2a
    have hle : a ^ (k + 1 - a) ≤ (n + 2) ^ C := le_trans hpow hfact
    have h4eq : (4 ^ k) ^ 100 = 2 ^ (200 * k) := by
      calc
        (4 ^ k) ^ 100 = (2 ^ 2) ^ (k * 100) := by rw [← pow_mul]; norm_num
        _ = 2 ^ (2 * (k * 100)) := by rw [← pow_mul]
        _ = 2 ^ (200 * k) := by ring_nf
    by_cases hC : C = 0
    · subst hC
      simp only [pow_zero] at hfact
      have hk0 : k = 0 := by
        by_contra hne
        have h21 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h2f : 2 ^ k ≤ (k + 1).factorial := two_pow_le_factorial k
        omega
      omega
    · have hexp : 200 * k * C ≤ (400 * C + 1) * (k + 1 - a) := by
        have hka : k ≤ 2 * (k + 1 - a) := by omega
        calc
          200 * k * C = 200 * C * k := by ring
          _ ≤ 200 * C * (2 * (k + 1 - a)) := Nat.mul_le_mul_left _ hka
          _ = 400 * C * (k + 1 - a) := by ring
          _ ≤ (400 * C + 1) * (k + 1 - a) := Nat.mul_le_mul_right _ (by omega)
      have h2pow : (2 ^ (200 * k)) ^ C ≤ (n + 2) ^ C := by
        calc
          (2 ^ (200 * k)) ^ C = 2 ^ (200 * k * C) := by rw [← pow_mul]
          _ ≤ 2 ^ ((400 * C + 1) * (k + 1 - a)) := Nat.pow_le_pow_right (by omega) hexp
          _ = a ^ (k + 1 - a) := by rw [pow_mul]
          _ ≤ (n + 2) ^ C := hle
      have hbase : 2 ^ (200 * k) ≤ n + 2 := by
        by_contra hgt
        push Not at hgt
        have := Nat.pow_lt_pow_left hgt hC
        omega
      rw [h4eq]
      calc
        2 ^ (200 * k) ≤ 1 * (n + 2) := by simpa using hbase
        _ ≤ 4 ^ (100 * K0) * (n + 2) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-! ### Part 2: Coprime-basis support and signed-lift combinatorics -/

lemma coprime_iff_disjoint_fac {n : ℕ} {w : Fin n → Fin n → ℕ}
    {fac : Fin n → Fin n → List ℕ}
    (hge2 : ∀ i j g, g ∈ fac i j → 2 ≤ g)
    (hcop : ∀ i1 j1 i2 j2 g1 g2,
      g1 ∈ fac i1 j1 → g2 ∈ fac i2 j2 → g1 ≠ g2 → g1.Coprime g2)
    (hdvd : ∀ i j, 0 < w i j → (fac i j).prod ∣ w i j)
    (hprime : ∀ i j p, 0 < w i j → p.Prime → p ∣ w i j → ∃ g ∈ fac i j, p ∣ g)
    {i1 j1 i2 j2 : Fin n} (h1 : 0 < w i1 j1) (h2 : 0 < w i2 j2) :
    (w i1 j1).Coprime (w i2 j2) ↔ Disjoint (fac i1 j1).toFinset (fac i2 j2).toFinset := by
  constructor
  · intro hc
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have hg1' : g ∈ fac i1 j1 := List.mem_toFinset.mp hg1
    have hg2' : g ∈ fac i2 j2 := List.mem_toFinset.mp hg2
    have hd1 : g ∣ w i1 j1 := dvd_trans (List.dvd_prod hg1') (hdvd i1 j1 h1)
    have hd2 : g ∣ w i2 j2 := dvd_trans (List.dvd_prod hg2') (hdvd i2 j2 h2)
    have hgd : g ∣ Nat.gcd (w i1 j1) (w i2 j2) := Nat.dvd_gcd hd1 hd2
    rw [hc.gcd_eq_one] at hgd
    have h2g : 2 ≤ g := hge2 i1 j1 g hg1'
    have hle1 : g ≤ 1 := Nat.le_of_dvd (by omega) hgd
    omega
  · intro hdisj
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ w i1 j1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ w i2 j2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    obtain ⟨g1, hg1, hpg1⟩ := hprime i1 j1 p h1 hp hp1
    obtain ⟨g2, hg2, hpg2⟩ := hprime i2 j2 p h2 hp hp2
    have hneq : g1 ≠ g2 := by
      intro heq
      subst heq
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hg1) (List.mem_toFinset.mpr hg2)
    have hcg : g1.Coprime g2 := hcop i1 j1 i2 j2 g1 g2 hg1 hg2 hneq
    have hpg : p ∣ Nat.gcd g1 g2 := Nat.dvd_gcd hpg1 hpg2
    rw [hcg.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

lemma card_V_le_two_mul_E {n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {E : List (ℕ × ℕ)} {V : Finset (Fin n × Finset ℕ)} {lbl : Fin n × Finset ℕ → ℕ}
    (hloopless : ∀ i, F i i = none)
    (hsym : ∀ i j, F i j = F j i)
    (hV : ∀ i A, (i, A) ∈ V ↔ ∃ j L, F i j = some L ∧ A ⊆ L.toFinset)
    (hinj : ∀ v1 ∈ V, ∀ v2 ∈ V, lbl v1 = lbl v2 → v1 = v2)
    (hEiff : ∀ u v, (u, v) ∈ E ↔ u < v ∧
      ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
        lbl (i, A) = u ∧ lbl (j, B) = v) :
    V.card ≤ 2 * E.length := by
  have hsub : V.image lbl ⊆ E.toFinset.image Prod.fst ∪ E.toFinset.image Prod.snd := by
    intro x hx
    obtain ⟨⟨i, A⟩, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, L, hFij, hA⟩ := (hV i A).mp hv
    have hij : i ≠ j := by
      intro heq
      subst heq
      rw [hloopless] at hFij
      simp at hFij
    have hvj : (j, ∅) ∈ V := (hV j ∅).mpr ⟨i, L, by rwa [hsym], Finset.empty_subset _⟩
    have hne : lbl (i, A) ≠ lbl (j, ∅) := by
      intro heq
      have := hinj (i, A) hv (j, ∅) hvj heq
      exact hij (congrArg Prod.fst this)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (lbl (i, A), lbl (j, ∅)) ∈ E :=
        (hEiff _ _).mpr ⟨hlt, i, j, L, A, ∅, hFij, hA, Finset.empty_subset _, rfl, rfl⟩
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(lbl (i, A), lbl (j, ∅)), List.mem_toFinset.mpr hmem, rfl⟩)
    · have hmem : (lbl (j, ∅), lbl (i, A)) ∈ E :=
        (hEiff _ _).mpr ⟨hgt, j, i, L, ∅, A, by rwa [hsym], Finset.empty_subset _, hA, rfl, rfl⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(lbl (j, ∅), lbl (i, A)), List.mem_toFinset.mpr hmem, rfl⟩)
  have hcard_img : (V.image lbl).card = V.card :=
    Finset.card_image_of_injOn (fun v1 hv1 v2 hv2 h => hinj v1 hv1 v2 hv2 h)
  calc
    V.card = (V.image lbl).card := hcard_img.symm
    _ ≤ (E.toFinset.image Prod.fst ∪ E.toFinset.image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (E.toFinset.image Prod.fst).card + (E.toFinset.image Prod.snd).card :=
      Finset.card_union_le _ _
    _ ≤ E.toFinset.card + E.toFinset.card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ E.length + E.length := Nat.add_le_add (List.toFinset_card_le E) (List.toFinset_card_le E)
    _ = 2 * E.length := by ring

lemma E_length_le_sum_four_pow {n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {E : List (ℕ × ℕ)} {lbl : Fin n × Finset ℕ → ℕ}
    (hnd : E.Nodup)
    (hEiff : ∀ u v, (u, v) ∈ E ↔ u < v ∧
      ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
        lbl (i, A) = u ∧ lbl (j, B) = v) :
    E.length ≤ ∑ i : Fin n, ∑ j : Fin n,
      match F i j with | none => 0 | some L => 4 ^ L.length := by
  let S : Finset (ℕ × ℕ) :=
    Finset.univ.biUnion (fun i : Fin n =>
      Finset.univ.biUnion (fun j : Fin n =>
        match F i j with
        | none => ∅
        | some L =>
          (L.toFinset.powerset ×ˢ L.toFinset.powerset).image
            (fun p : Finset ℕ × Finset ℕ => (lbl (i, p.1), lbl (j, p.2)))))
  have hsub : E.toFinset ⊆ S := by
    intro ⟨u, v⟩ huv
    obtain ⟨_, i, j, L, A, B, hFij, hA, hB, rfl, rfl⟩ :=
      (hEiff u v).mp (List.mem_toFinset.mp huv)
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, j, ?_⟩
    rw [hFij]
    exact Finset.mem_image.mpr
      ⟨(A, B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA, Finset.mem_powerset.mpr hB⟩, rfl⟩
  have hcardE : E.length = E.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  rw [hcardE]
  calc
    E.toFinset.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin n, (Finset.univ.biUnion (fun j : Fin n =>
        match F i j with
        | none => (∅ : Finset (ℕ × ℕ))
        | some L =>
          (L.toFinset.powerset ×ˢ L.toFinset.powerset).image
            (fun p : Finset ℕ × Finset ℕ => (lbl (i, p.1), lbl (j, p.2))))).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        (match F i j with
        | none => (∅ : Finset (ℕ × ℕ))
        | some L =>
          (L.toFinset.powerset ×ˢ L.toFinset.powerset).image
            (fun p : Finset ℕ × Finset ℕ => (lbl (i, p.1), lbl (j, p.2)))).card := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_biUnion_le
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        match F i j with | none => 0 | some L => 4 ^ L.length := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      cases hF : F i j with
      | none => simp
      | some L =>
        simp only
        calc
          ((L.toFinset.powerset ×ˢ L.toFinset.powerset).image
              (fun p : Finset ℕ × Finset ℕ => (lbl (i, p.1), lbl (j, p.2)))).card
            ≤ (L.toFinset.powerset ×ˢ L.toFinset.powerset).card := Finset.card_image_le
          _ = 2 ^ L.toFinset.card * 2 ^ L.toFinset.card := by
            rw [Finset.card_product, Finset.card_powerset]
          _ = 4 ^ L.toFinset.card := by
            rw [← mul_pow]; norm_num
          _ ≤ 4 ^ L.length := Nat.pow_le_pow_right (by omega) (List.toFinset_card_le L)

lemma E_length_bounds {C n : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    {E : List (ℕ × ℕ)} {lbl : Fin n × Finset ℕ → ℕ}
    (hnd : E.Nodup)
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    (hEiff : ∀ u v, (u, v) ∈ E ↔ u < v ∧
      ∃ i j L A B, F i j = some L ∧ A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧
        lbl (i, A) = u ∧ lbl (j, B) = v) :
    E.length ^ 100 ≤ 4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2) ^ 201 ∧
      E.length ≤ n ^ (2 * C + 2) := by
  have hsum := E_length_le_sum_four_pow hnd hEiff
  have hterm_poly : ∀ i j : Fin n,
      (match F i j with | none => 0 | some L => 4 ^ L.length) ≤ n ^ (2 * C) := by
    intro i j
    cases hFij : F i j with
    | none => exact Nat.zero_le _
    | some L =>
      obtain ⟨hLnd, hL2, hLprod⟩ := hF i j L hFij
      have h2k : 2 ^ L.length ≤ n ^ C :=
        le_trans (two_pow_le_factorial L.length) (le_trans (factorial_le_list_prod L hLnd hL2) hLprod)
      calc
        4 ^ L.length = (2 ^ L.length) ^ 2 := by
          rw [← pow_mul, mul_comm L.length 2, pow_mul]; norm_num
        _ ≤ (n ^ C) ^ 2 := Nat.pow_le_pow_left h2k 2
        _ = n ^ (2 * C) := by rw [← pow_mul, mul_comm C 2]
  have hpoly : E.length ≤ n ^ (2 * C + 2) := by
    calc
      E.length ≤ ∑ _i : Fin n, ∑ _j : Fin n, n ^ (2 * C) := by
        refine le_trans hsum (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_poly i j)
      _ = n * (n * n ^ (2 * C)) := by simp
      _ = n ^ (2 * C + 2) := by ring
  have h100 : E.length ^ 100 ≤ 4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2) ^ 201 := by
    set M : ℕ := Finset.univ.sup (fun p : Fin n × Fin n =>
      match F p.1 p.2 with | none => 0 | some L => 4 ^ L.length)
    have hE_le : E.length ≤ n * n * M := by
      calc
        E.length ≤ ∑ i : Fin n, ∑ j : Fin n, M := by
          refine le_trans hsum (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          exact Finset.le_sup (f := fun p : Fin n × Fin n =>
            match F p.1 p.2 with | none => 0 | some L => 4 ^ L.length) (Finset.mem_univ (i, j))
        _ = n * n * M := by simp [mul_assoc]
    have hM100 : M ^ 100 ≤ 4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2) := by
      by_cases hM0 : M = 0
      · rw [hM0]; simp
      · have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [M, hemp] at hM0
        obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup _ hne
          (fun p : Fin n × Fin n => match F p.1 p.2 with | none => 0 | some L => 4 ^ L.length)
        have hMeq : M = match F i j with | none => 0 | some L => 4 ^ L.length := hij
        rw [hMeq]
        cases hFij : F i j with
        | none => simp
        | some L =>
          obtain ⟨hLnd, hL2, hLprod⟩ := hF i j L hFij
          have hfact : (L.length + 1).factorial ≤ (n + 2) ^ C :=
            le_trans (factorial_le_list_prod L hLnd hL2)
              (le_trans hLprod (Nat.pow_le_pow_left (by omega) C))
          exact four_pow_100_le C L.length n hfact
    calc
      E.length ^ 100 ≤ (n * n * M) ^ 100 := Nat.pow_le_pow_left hE_le 100
      _ = (n * n) ^ 100 * M ^ 100 := mul_pow _ _ _
      _ ≤ ((n + 2) * (n + 2)) ^ 100 * (4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 100) hM100
      _ = 4 ^ (100 * (2 * 2 ^ (400 * C + 1))) * (n + 2) ^ 201 := by ring
  exact ⟨h100, hpoly⟩

lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

lemma list_triangle_sum_eq_finset {E : List (ℕ × ℕ)} (hnd : E.Nodup) :
    ∃ TE : Finset (ℕ × ℕ × ℕ),
      (∀ u v z, (u, v, z) ∈ TE ↔ (u, v) ∈ E ∧ (v, z) ∈ E ∧ (u, z) ∈ E) ∧
      (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
        (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum)).sum =
      ∑ t ∈ TE, (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) := by
  let S2 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (E.toFinset ×ˢ E.toFinset).filter (fun ef => ef.2.1 = ef.1.2 ∧ (ef.1.1, ef.2.2) ∈ E)
  let TE : Finset (ℕ × ℕ × ℕ) := S2.image (fun ef => (ef.1.1, ef.1.2, ef.2.2))
  refine ⟨TE, ?_, ?_⟩
  · intro u v z
    simp only [TE, S2, Finset.mem_image, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
    constructor
    · rintro ⟨⟨⟨u', v'⟩, ⟨v'', z'⟩⟩, ⟨⟨h1, h2⟩, hv, h3⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      dsimp only at hv h2 h3
      rw [hv] at h2
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((u, v), (v, z)), ⟨⟨h1, h2⟩, rfl, h3⟩, rfl⟩
  · rw [← List.sum_toFinset _ hnd]
    have hinner : ∀ e ∈ E.toFinset,
        ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
          (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum =
        ∑ f ∈ E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E),
          (-1 : ℤ) ^ (e.1 + e.2 + f.2) := by
      intro e _
      have hndf : (E.filter (fun f => decide (f.1 = e.2 ∧ (e.1, f.2) ∈ E))).Nodup :=
        hnd.filter _
      rw [← List.sum_toFinset _ hndf]
      congr 1
      ext f
      simp
    rw [Finset.sum_congr rfl hinner]
    have hsig0 :
        (∑ e ∈ E.toFinset, ∑ f ∈ E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E),
          (-1 : ℤ) ^ (e.1 + e.2 + f.2)) =
        ∑ x ∈ E.toFinset.sigma (fun e => E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)),
          (-1 : ℤ) ^ (x.1.1 + x.1.2 + x.2.2) := by
      rw [Finset.sum_sigma]
    rw [hsig0]
    have hsig :
        (∑ x ∈ E.toFinset.sigma (fun e => E.toFinset.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)),
          (-1 : ℤ) ^ (x.1.1 + x.1.2 + x.2.2)) =
        ∑ ef ∈ S2, (-1 : ℤ) ^ (ef.1.1 + ef.1.2 + ef.2.2) := by
      refine Finset.sum_nbij (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx
        simp only [S2, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
      · intro x1 _ x2 _ h
        cases x1; cases x2
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2]
      · intro ef hef
        simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_product] at hef
        exact ⟨⟨ef.1, ef.2⟩, by simp [List.mem_toFinset.mp hef.1.1, List.mem_toFinset.mp hef.1.2, hef.2], rfl⟩
      · intro _ _; rfl
    rw [hsig]
    have hinj_img : Set.InjOn (fun ef : (ℕ × ℕ) × (ℕ × ℕ) => (ef.1.1, ef.1.2, ef.2.2)) (S2 : Set _) := by
      intro ef1 h1 ef2 h2 heq
      simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_product] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases ef1 with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases ef2 with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      dsimp only at h1 h2 heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hc1 : c1 = b1 := h1.2.1
      have hc2 : c2 = b1 := h2.2.1
      rw [hc1, hc2]
    rw [Finset.sum_image hinj_img]

lemma triple_eq_of_lt_and_set_eq {a1 b1 c1 a2 b2 c2 : ℕ}
    (h1 : a1 < b1) (h2 : b1 < c1) (h3 : a2 < b2) (h4 : b2 < c2)
    (hs : ({a1, b1, c1} : Finset ℕ) = {a2, b2, c2}) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hm1 : a1 ∈ ({a2, b2, c2} : Finset ℕ) := by rw [← hs]; simp
  have hm2 : b1 ∈ ({a2, b2, c2} : Finset ℕ) := by rw [← hs]; simp
  have hm3 : c1 ∈ ({a2, b2, c2} : Finset ℕ) := by rw [← hs]; simp
  have hn1 : a2 ∈ ({a1, b1, c1} : Finset ℕ) := by rw [hs]; simp
  have hn2 : b2 ∈ ({a1, b1, c1} : Finset ℕ) := by rw [hs]; simp
  have hn3 : c2 ∈ ({a1, b1, c1} : Finset ℕ) := by rw [hs]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hn1 hn2 hn3
  omega

lemma exists_sorted_triple (x y z : ℕ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ a + b + c = x + y + z ∧
      ({a, b, c} : Finset ℕ) = {x, y, z} := by
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact ⟨x, y, z, h1, h2, rfl, rfl⟩
    · rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact ⟨x, z, y, h3, h2, by omega, by ext w; simp; tauto⟩
      · exact ⟨z, x, y, h3, h1, by omega, by ext w; simp; tauto⟩
  · rcases lt_or_gt_of_ne hxz with h3 | h3
    · exact ⟨y, x, z, h1, h3, by omega, by ext w; simp; tauto⟩
    · rcases lt_or_gt_of_ne hyz with h2 | h2
      · exact ⟨y, z, x, h2, h3, by omega, by ext w; simp; tauto⟩
      · exact ⟨z, y, x, h2, h1, by omega, by ext w; simp; tauto⟩

lemma signed_triangle_sum_eq {n : ℕ} {w : Fin n → Fin n → ℕ}
    {fac : Fin n → Fin n → List ℕ}
    {E : List (ℕ × ℕ)} {V : Finset (Fin n × Finset ℕ)} {lbl : Fin n × Finset ℕ → ℕ}
    (hloopless : ∀ i, w i i = 0)
    (hsym_w : ∀ i j, w i j = w j i)
    (hsym_f : ∀ i j, fac i j = fac j i)
    (hge2 : ∀ i j g, g ∈ fac i j → 2 ≤ g)
    (hcop : ∀ i1 j1 i2 j2 g1 g2,
      g1 ∈ fac i1 j1 → g2 ∈ fac i2 j2 → g1 ≠ g2 → g1.Coprime g2)
    (hdvd : ∀ i j, 0 < w i j → (fac i j).prod ∣ w i j)
    (hprime : ∀ i j p, 0 < w i j → p.Prime → p ∣ w i j → ∃ g ∈ fac i j, p ∣ g)
    (hnd : E.Nodup)
    (hV : ∀ i A, (i, A) ∈ V ↔
      ∃ j L, (if w i j = 0 then none else some (fac i j)) = some L ∧ A ⊆ L.toFinset)
    (hinj : ∀ v1 ∈ V, ∀ v2 ∈ V, lbl v1 = lbl v2 → v1 = v2)
    (hpar : ∀ v ∈ V, lbl v % 2 = v.2.card % 2)
    (hEiff : ∀ u v, (u, v) ∈ E ↔ u < v ∧
      ∃ i j L A B, (if w i j = 0 then none else some (fac i j)) = some L ∧
        A ⊆ L.toFinset ∧ B ⊆ L.toFinset ∧ lbl (i, A) = u ∧ lbl (j, B) = v) :
    let coeff := fun (a b : ℕ) => ∑ v ∈ (a.primeFactors ∩ b.primeFactors).powerset, (-1 : ℤ) ^ v.card
    (E.map (fun e => ((E.filter (fun f => f.1 = e.2 ∧ (e.1, f.2) ∈ E)).map
      (fun f => (-1 : ℤ) ^ (e.1 + e.2 + f.2))).sum)).sum =
    (∑ t : Fin n × Fin n × Fin n,
      let i := t.1
      let j := t.2.1
      let k := t.2.2
      let a := w i j
      let b := w j k
      let c := w k i
      if i < j ∧ j < k ∧ 0 < a ∧ 0 < b ∧ 0 < c then coeff a b * coeff b c * coeff c a else 0) := by
  dsimp only
  obtain ⟨TE, hTE_mem, hLHS⟩ := list_triangle_sum_eq_finset hnd
  rw [hLHS]
  let Ttri : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ 0 < w t.1 t.2.1 ∧ 0 < w t.2.1 t.2.2 ∧ 0 < w t.2.2 t.1)
  let Tlift : Finset ((Fin n × Fin n × Fin n) × (Finset ℕ × Finset ℕ × Finset ℕ)) :=
    Ttri.biUnion (fun t =>
      let Sij := (fac t.1 t.2.1).toFinset
      let Sjk := (fac t.2.1 t.2.2).toFinset
      let Ski := (fac t.2.2 t.1).toFinset
      ((Sij ∩ Ski).powerset ×ˢ ((Sij ∩ Sjk).powerset ×ˢ (Sjk ∩ Ski).powerset)).image
        (fun s => (t, s)))
  have hTlift_mem : ∀ t A B C,
      (t, (A, B, C)) ∈ Tlift ↔
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        0 < w t.1 t.2.1 ∧ 0 < w t.2.1 t.2.2 ∧ 0 < w t.2.2 t.1 ∧
        A ⊆ (fac t.1 t.2.1).toFinset ∩ (fac t.2.2 t.1).toFinset ∧
        B ⊆ (fac t.1 t.2.1).toFinset ∩ (fac t.2.1 t.2.2).toFinset ∧
        C ⊆ (fac t.2.1 t.2.2).toFinset ∩ (fac t.2.2 t.1).toFinset := by
    intro t A B C
    simp only [Tlift, Ttri, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product, Finset.mem_powerset, Prod.mk.injEq]
    constructor
    · rintro ⟨t', ht', ⟨A', B', C'⟩, ⟨hA, hB, hC⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2, hA, hB, hC⟩
    · rintro ⟨h1, h2, h3, h4, h5, hA, hB, hC⟩
      exact ⟨t, ⟨h1, h2, h3, h4, h5⟩, (A, B, C), ⟨hA, hB, hC⟩, rfl, rfl⟩
  have hedge_of_adj : ∀ {i j : Fin n} {A B : Finset ℕ},
      0 < w i j → A ⊆ (fac i j).toFinset → B ⊆ (fac i j).toFinset →
      lbl (i, A) < lbl (j, B) → (lbl (i, A), lbl (j, B)) ∈ E := by
    intro i j A B hwij hA hB hlt
    refine (hEiff _ _).mpr ⟨hlt, i, j, fac i j, A, B, ?_, hA, hB, rfl, rfl⟩
    simp [Nat.ne_of_gt hwij]
  -- Bijection between Tlift and TE using Finset.sum_nbij' via the set of 3 labels (Finset.card = 3)!
  -- Map each element of Tlift to its 3-element set of labels in `Finset ℕ`, and each element of TE to `{u, v, z}`!
  let setOfTE : ℕ × ℕ × ℕ → Finset ℕ := fun t => {t.1, t.2.1, t.2.2}
  let setOfLift : (Fin n × Fin n × Fin n) × (Finset ℕ × Finset ℕ × Finset ℕ) → Finset ℕ :=
    fun q => {lbl (q.1.1, q.2.1), lbl (q.1.2.1, q.2.2.1), lbl (q.1.2.2, q.2.2.2)}
  -- Even cleaner: compare both sums via Finset.sum_bij using a direct relation on `TE` and `Tlift`!
  have hbi :
      ∑ t ∈ TE, (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) =
      ∑ q ∈ Tlift, (-1 : ℤ) ^ (q.2.1.card + q.2.2.1.card + q.2.2.2.card) := by
    -- Rewrite both as sums over `S = TE.image setOfTE`!
    let S : Finset (Finset ℕ) := TE.image setOfTE
    have hTE_inj : Set.InjOn setOfTE (TE : Set _) := by
      intro ⟨u1, v1, z1⟩ h1 ⟨u2, v2, z2⟩ h2 heq
      obtain ⟨huv1, hvz1, _⟩ := (hTE_mem u1 v1 z1).mp h1
      obtain ⟨huv2, hvz2, _⟩ := (hTE_mem u2 v2 z2).mp h2
      have hlt1 : u1 < v1 := ((hEiff u1 v1).mp huv1).1
      have hlt2 : v1 < z1 := ((hEiff v1 z1).mp hvz1).1
      have hlt3 : u2 < v2 := ((hEiff u2 v2).mp huv2).1
      have hlt4 : v2 < z2 := ((hEiff v2 z2).mp hvz2).1
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_lt_and_set_eq hlt1 hlt2 hlt3 hlt4 heq
      rfl
    have hLift_inj : Set.InjOn setOfLift (Tlift : Set _) := by
      rintro ⟨⟨i1, j1, k1⟩, ⟨A1, B1, C1⟩⟩ hq1 ⟨⟨i2, j2, k2⟩, ⟨A2, B2, C2⟩⟩ hq2 hsets
      dsimp only [setOfLift] at hsets
      obtain ⟨hij1, hjk1, hwij1, hwjk1, hwki1, hA1, hB1, hC1⟩ := (hTlift_mem _ _ _ _).mp hq1
      obtain ⟨hij2, hjk2, hwij2, hwjk2, hwki2, hA2, hB2, hC2⟩ := (hTlift_mem _ _ _ _).mp hq2
      have hV1a : (i1, A1) ∈ V :=
        (hV i1 A1).mpr ⟨j1, fac i1 j1, by simp [Nat.ne_of_gt hwij1], Finset.Subset.trans hA1 Finset.inter_subset_left⟩
      have hV1b : (j1, B1) ∈ V :=
        (hV j1 B1).mpr ⟨k1, fac j1 k1, by simp [Nat.ne_of_gt hwjk1], Finset.Subset.trans hB1 Finset.inter_subset_right⟩
      have hV1c : (k1, C1) ∈ V :=
        (hV k1 C1).mpr ⟨i1, fac k1 i1, by simp [Nat.ne_of_gt hwki1], Finset.Subset.trans hC1 Finset.inter_subset_right⟩
      have hV2a : (i2, A2) ∈ V :=
        (hV i2 A2).mpr ⟨j2, fac i2 j2, by simp [Nat.ne_of_gt hwij2], Finset.Subset.trans hA2 Finset.inter_subset_left⟩
      have hV2b : (j2, B2) ∈ V :=
        (hV j2 B2).mpr ⟨k2, fac j2 k2, by simp [Nat.ne_of_gt hwjk2], Finset.Subset.trans hB2 Finset.inter_subset_right⟩
      have hV2c : (k2, C2) ∈ V :=
        (hV k2 C2).mpr ⟨i2, fac k2 i2, by simp [Nat.ne_of_gt hwki2], Finset.Subset.trans hC2 Finset.inter_subset_right⟩
      have hVsets : ({(i1, A1), (j1, B1), (k1, C1)} : Finset (Fin n × Finset ℕ)) =
          {(i2, A2), (j2, B2), (k2, C2)} := by
        ext v
        constructor
        · intro hv
          have hvV : v ∈ V := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
          have hlv : lbl v ∈ ({lbl (i2, A2), lbl (j2, B2), lbl (k2, C2)} : Finset ℕ) := by
            rw [← hsets]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl <;> simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlv ⊢
          rcases hlv with h | h | h
          · left; exact hinj v hvV _ hV2a h
          · right; left; exact hinj v hvV _ hV2b h
          · right; right; exact hinj v hvV _ hV2c h
        · intro hv
          have hvV : v ∈ V := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
          have hlv : lbl v ∈ ({lbl (i1, A1), lbl (j1, B1), lbl (k1, C1)} : Finset ℕ) := by
            rw [hsets]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl <;> simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlv ⊢
          rcases hlv with h | h | h
          · left; exact hinj v hvV _ hV1a h
          · right; left; exact hinj v hvV _ hV1b h
          · right; right; exact hinj v hvV _ hV1c h
      have hfst : ({i1.val, j1.val, k1.val} : Finset ℕ) = {i2.val, j2.val, k2.val} := by
        have := congrArg (Finset.image (fun v : Fin n × Finset ℕ => v.1.val)) hVsets
        simpa only [Finset.image_insert, Finset.image_singleton] using this
      obtain ⟨hi_v, hj_v, hk_v⟩ := triple_eq_of_lt_and_set_eq hij1 hjk1 hij2 hjk2 hfst
      have hi_eq : i1 = i2 := Fin.ext hi_v
      have hj_eq : j1 = j2 := Fin.ext hj_v
      have hk_eq : k1 = k2 := Fin.ext hk_v
      subst hi_eq hj_eq hk_eq
      have hm1 : (i1, A1) ∈ ({(i1, A2), (j1, B2), (k1, C2)} : Finset _) := by rw [← hVsets]; simp
      have hm2 : (j1, B1) ∈ ({(i1, A2), (j1, B2), (k1, C2)} : Finset _) := by rw [← hVsets]; simp
      have hm3 : (k1, C1) ∈ ({(i1, A2), (j1, B2), (k1, C2)} : Finset _) := by rw [← hVsets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2 hm3
      have hA_eq : A1 = A2 := by
        rcases hm1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (ne_of_lt hij1 h).elim
        · exact (ne_of_lt (lt_trans hij1 hjk1) h).elim
      have hB_eq : B1 = B2 := by
        rcases hm2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact (ne_of_gt hij1 h).elim
        · exact h
        · exact (ne_of_lt hjk1 h).elim
      have hC_eq : C1 = C2 := by
        rcases hm3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact (ne_of_gt (lt_trans hij1 hjk1) h).elim
        · exact (ne_of_gt hjk1 h).elim
        · exact h
      rw [hA_eq, hB_eq, hC_eq]
    have hImgEq : Tlift.image setOfLift = S := by
      ext s
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨i, j, k⟩, ⟨A, B, C⟩⟩, hq, rfl⟩
        obtain ⟨hij, hjk, hwij, hwjk, hwki, hA, hB, hC⟩ := (hTlift_mem _ _ _ _).mp hq
        have hAij : A ⊆ (fac i j).toFinset := Finset.Subset.trans hA Finset.inter_subset_left
        have hAki : A ⊆ (fac k i).toFinset := Finset.Subset.trans hA Finset.inter_subset_right
        have hBij : B ⊆ (fac i j).toFinset := Finset.Subset.trans hB Finset.inter_subset_left
        have hBjk : B ⊆ (fac j k).toFinset := Finset.Subset.trans hB Finset.inter_subset_right
        have hCjk : C ⊆ (fac j k).toFinset := Finset.Subset.trans hC Finset.inter_subset_left
        have hCki : C ⊆ (fac k i).toFinset := Finset.Subset.trans hC Finset.inter_subset_right
        have hvA : (i, A) ∈ V := (hV i A).mpr ⟨j, fac i j, by simp [Nat.ne_of_gt hwij], hAij⟩
        have hvB : (j, B) ∈ V := (hV j B).mpr ⟨k, fac j k, by simp [Nat.ne_of_gt hwjk], hBjk⟩
        have hvC : (k, C) ∈ V := (hV k C).mpr ⟨i, fac k i, by simp [Nat.ne_of_gt hwki], hCki⟩
        have hneAB : lbl (i, A) ≠ lbl (j, B) := fun h =>
          (ne_of_lt hij) (congrArg Prod.fst (hinj _ hvA _ hvB h))
        have hneBC : lbl (j, B) ≠ lbl (k, C) := fun h =>
          (ne_of_lt hjk) (congrArg Prod.fst (hinj _ hvB _ hvC h))
        have hneAC : lbl (i, A) ≠ lbl (k, C) := fun h =>
          (ne_of_lt (lt_trans hij hjk)) (congrArg Prod.fst (hinj _ hvA _ hvC h))
        obtain ⟨a, b, c, hab, hbc, _, hset⟩ :=
          exists_sorted_triple (lbl (i, A)) (lbl (j, B)) (lbl (k, C)) hneAB hneBC hneAC
        have hpair : ∀ x y : Fin n × Finset ℕ,
            x ∈ ({(i, A), (j, B), (k, C)} : Finset _) →
            y ∈ ({(i, A), (j, B), (k, C)} : Finset _) →
            lbl x < lbl y → (lbl x, lbl y) ∈ E := by
          intro x y hx hy hlt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (lt_irrefl _ hlt).elim
          · exact hedge_of_adj hwij hAij hBij hlt
          · exact hedge_of_adj (by rwa [hsym_w]) (by rwa [hsym_f]) (by rwa [hsym_f]) hlt
          · exact hedge_of_adj (by rwa [hsym_w]) (by rwa [hsym_f]) (by rwa [hsym_f]) hlt
          · exact (lt_irrefl _ hlt).elim
          · exact hedge_of_adj hwjk hBjk hCjk hlt
          · exact hedge_of_adj hwki hCki hAki hlt
          · exact hedge_of_adj (by rwa [hsym_w]) (by rwa [hsym_f]) (by rwa [hsym_f]) hlt
          · exact (lt_irrefl _ hlt).elim
        have hpick : ∀ m, m ∈ ({a, b, c} : Finset ℕ) →
            ∃ x ∈ ({(i, A), (j, B), (k, C)} : Finset _), lbl x = m := by
          intro m hm
          rw [hset] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨(i, A), by simp, rfl⟩
          · exact ⟨(j, B), by simp, rfl⟩
          · exact ⟨(k, C), by simp, rfl⟩
        obtain ⟨x1, hx1, h1⟩ := hpick a (by simp)
        obtain ⟨x2, hx2, h2⟩ := hpick b (by simp)
        obtain ⟨x3, hx3, h3⟩ := hpick c (by simp)
        refine ⟨(a, b, c), (hTE_mem a b c).mpr ⟨?_, ?_, ?_⟩, hset⟩
        · rw [← h1, ← h2]; exact hpair x1 x2 hx1 hx2 (by rw [h1, h2]; exact hab)
        · rw [← h2, ← h3]; exact hpair x2 x3 hx2 hx3 (by rw [h2, h3]; exact hbc)
        · rw [← h1, ← h3]; exact hpair x1 x3 hx1 hx3 (by rw [h1, h3]; exact lt_trans hab hbc)
      · rintro ⟨⟨u, v, z⟩, htez, rfl⟩
        obtain ⟨huv, hvz, huz⟩ := (hTE_mem u v z).mp htez
        obtain ⟨_, i1, j1, L1, A1, B1, hF1, hA1, hB1, hu1, hv1⟩ := (hEiff u v).mp huv
        obtain ⟨_, i2, j2, L2, A2, B2, hF2, hA2, hB2, hv2, hz2⟩ := (hEiff v z).mp hvz
        obtain ⟨_, i3, j3, L3, A3, B3, hF3, hA3, hB3, hu3, hz3⟩ := (hEiff u z).mp huz
        have hw1 : 0 < w i1 j1 := by
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hF1; simp at hF1
        have hw2 : 0 < w i2 j2 := by
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hF2; simp at hF2
        have hw3 : 0 < w i3 j3 := by
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hF3; simp at hF3
        have hL1 : L1 = fac i1 j1 := by simp [Nat.ne_of_gt hw1] at hF1; exact hF1.symm
        have hL2 : L2 = fac i2 j2 := by simp [Nat.ne_of_gt hw2] at hF2; exact hF2.symm
        have hL3 : L3 = fac i3 j3 := by simp [Nat.ne_of_gt hw3] at hF3; exact hF3.symm
        subst hL1 hL2 hL3
        have hV_j1 : (j1, B1) ∈ V :=
          (hV j1 B1).mpr ⟨i1, fac j1 i1, by rw [hsym_w, hsym_f]; simp [Nat.ne_of_gt hw1], by rwa [hsym_f]⟩
        have hV_i2 : (i2, A2) ∈ V := (hV i2 A2).mpr ⟨j2, fac i2 j2, hF2, hA2⟩
        have hV_i1 : (i1, A1) ∈ V := (hV i1 A1).mpr ⟨j1, fac i1 j1, hF1, hA1⟩
        have hV_i3 : (i3, A3) ∈ V := (hV i3 A3).mpr ⟨j3, fac i3 j3, hF3, hA3⟩
        have hV_j2 : (j2, B2) ∈ V :=
          (hV j2 B2).mpr ⟨i2, fac j2 i2, by rw [hsym_w, hsym_f]; simp [Nat.ne_of_gt hw2], by rwa [hsym_f]⟩
        have hV_j3 : (j3, B3) ∈ V :=
          (hV j3 B3).mpr ⟨i3, fac j3 i3, by rw [hsym_w, hsym_f]; simp [Nat.ne_of_gt hw3], by rwa [hsym_f]⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj _ hV_j1 _ hV_i2 (hv1.trans hv2.symm))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj _ hV_i1 _ hV_i3 (hu1.trans hu3.symm))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj _ hV_j2 _ hV_j3 (hz2.trans hz3.symm))
        have hne12 : i1 ≠ j1 := fun h => by subst h; rw [hloopless] at hw1; omega
        have hne23 : j1 ≠ j2 := fun h => by subst h; rw [hloopless] at hw2; omega
        have hne13 : i1 ≠ j2 := fun h => by subst h; rw [hloopless] at hw3; omega
        have hbuild : ∀ (p1 p2 p3 : Fin n × Finset ℕ),
            p1.1 < p2.1 → p2.1 < p3.1 →
            ({p1, p2, p3} : Finset _) = {(i1, A1), (j1, B1), (j2, B2)} →
            ∃ q ∈ Tlift, setOfLift q = setOfTE (u, v, z) := by
          intro p1 p2 p3 hp12 hp23 hpset
          have hpair_info : ∀ x y : Fin n × Finset ℕ,
              x ∈ ({(i1, A1), (j1, B1), (j2, B2)} : Finset _) →
              y ∈ ({(i1, A1), (j1, B1), (j2, B2)} : Finset _) →
              x.1 ≠ y.1 →
              0 < w x.1 y.1 ∧ x.2 ⊆ (fac x.1 y.1).toFinset ∧ y.2 ⊆ (fac x.1 y.1).toFinset := by
            intro x y hx hy hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact ⟨hw1, hA1, hB1⟩
            · exact ⟨hw3, hA3, hB3⟩
            · exact ⟨by rwa [hsym_w], by rwa [hsym_f], by rwa [hsym_f]⟩
            · exact (hne rfl).elim
            · exact ⟨hw2, hA2, hB2⟩
            · exact ⟨by rwa [hsym_w], by rwa [hsym_f], by rwa [hsym_f]⟩
            · exact ⟨by rwa [hsym_w], by rwa [hsym_f], by rwa [hsym_f]⟩
            · exact (hne rfl).elim
          have hm1 : p1 ∈ ({(i1, A1), (j1, B1), (j2, B2)} : Finset _) := by rw [← hpset]; simp
          have hm2 : p2 ∈ ({(i1, A1), (j1, B1), (j2, B2)} : Finset _) := by rw [← hpset]; simp
          have hm3 : p3 ∈ ({(i1, A1), (j1, B1), (j2, B2)} : Finset _) := by rw [← hpset]; simp
          have h12 := hpair_info p1 p2 hm1 hm2 (ne_of_lt hp12)
          have h23 := hpair_info p2 p3 hm2 hm3 (ne_of_lt hp23)
          have h31 := hpair_info p3 p1 hm3 hm1 (ne_of_gt (lt_trans hp12 hp23))
          refine ⟨((p1.1, p2.1, p3.1), (p1.2, p2.2, p3.2)), ?_, ?_⟩
          · exact (hTlift_mem _ _ _ _).mpr
              ⟨hp12, hp23, h12.1, h23.1, h31.1,
                Finset.subset_inter h12.2.1 h31.2.2,
                Finset.subset_inter h12.2.2 h23.2.1,
                Finset.subset_inter h23.2.2 h31.2.1⟩
          · have := congrArg (Finset.image lbl) hpset
            simpa only [setOfLift, setOfTE, Finset.image_insert, Finset.image_singleton,
              hu1, hv1, hz2] using this
        rcases lt_or_gt_of_ne hne12 with h12 | h21
        · rcases lt_or_gt_of_ne hne23 with h23 | h32
          · exact hbuild (i1, A1) (j1, B1) (j2, B2) h12 h23 rfl
          · rcases lt_or_gt_of_ne hne13 with h13 | h31
            · exact hbuild (i1, A1) (j2, B2) (j1, B1) h13 h32 (by ext x; simp; tauto)
            · exact hbuild (j2, B2) (i1, A1) (j1, B1) h31 h12 (by ext x; simp; tauto)
        · rcases lt_or_gt_of_ne hne13 with h13 | h31
          · exact hbuild (j1, B1) (i1, A1) (j2, B2) h21 h13 (by ext x; simp; tauto)
          · rcases lt_or_gt_of_ne hne23 with h23 | h32
            · exact hbuild (j1, B1) (j2, B2) (i1, A1) h23 h31 (by ext x; simp; tauto)
            · exact hbuild (j2, B2) (j1, B1) (i1, A1) h32 h21 (by ext x; simp; tauto)
    -- Now rewrite both sums as `∑ s ∈ S, (-1 : ℤ) ^ (∑ x ∈ s, x)`!
    have hsum_TE :
        ∑ t ∈ TE, (-1 : ℤ) ^ (t.1 + t.2.1 + t.2.2) =
        ∑ s ∈ S, (-1 : ℤ) ^ (∑ x ∈ s, x) := by
      rw [Finset.sum_image hTE_inj]
      apply Finset.sum_congr rfl
      rintro ⟨u, v, z⟩ htez
      obtain ⟨huv, hvz, _⟩ := (hTE_mem u v z).mp htez
      have h1 : u < v := ((hEiff u v).mp huv).1
      have h2 : v < z := ((hEiff v z).mp hvz).1
      have hne1 : u ∉ ({v, z} : Finset ℕ) := by simp; omega
      have hne2 : v ∉ ({z} : Finset ℕ) := by simp; omega
      simp only [setOfTE, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      ring_nf
    have hsum_Lift :
        ∑ q ∈ Tlift, (-1 : ℤ) ^ (q.2.1.card + q.2.2.1.card + q.2.2.2.card) =
        ∑ s ∈ S, (-1 : ℤ) ^ (∑ x ∈ s, x) := by
      rw [← hImgEq, Finset.sum_image hLift_inj]
      apply Finset.sum_congr rfl
      rintro ⟨⟨i, j, k⟩, ⟨A, B, C⟩⟩ hq
      obtain ⟨hij, hjk, hwij, hwjk, hwki, hA, hB, hC⟩ := (hTlift_mem _ _ _ _).mp hq
      have hvA : (i, A) ∈ V :=
        (hV i A).mpr ⟨j, fac i j, by simp [Nat.ne_of_gt hwij], Finset.Subset.trans hA Finset.inter_subset_left⟩
      have hvB : (j, B) ∈ V :=
        (hV j B).mpr ⟨k, fac j k, by simp [Nat.ne_of_gt hwjk], Finset.Subset.trans hB Finset.inter_subset_right⟩
      have hvC : (k, C) ∈ V :=
        (hV k C).mpr ⟨i, fac k i, by simp [Nat.ne_of_gt hwki], Finset.Subset.trans hC Finset.inter_subset_right⟩
      have hneAB : lbl (i, A) ≠ lbl (j, B) := fun h =>
        (ne_of_lt hij) (congrArg Prod.fst (hinj _ hvA _ hvB h))
      have hneBC : lbl (j, B) ≠ lbl (k, C) := fun h =>
        (ne_of_lt hjk) (congrArg Prod.fst (hinj _ hvB _ hvC h))
      have hneAC : lbl (i, A) ≠ lbl (k, C) := fun h =>
        (ne_of_lt (lt_trans hij hjk)) (congrArg Prod.fst (hinj _ hvA _ hvC h))
      have h1 : lbl (i, A) ∉ ({lbl (j, B), lbl (k, C)} : Finset ℕ) := by simp [hneAB, hneAC]
      have h2 : lbl (j, B) ∉ ({lbl (k, C)} : Finset ℕ) := by simp [hneBC]
      simp only [setOfLift, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      apply neg_one_pow_eq_of_mod_two
      have hpA := hpar (i, A) hvA
      have hpB := hpar (j, B) hvB
      have hpC := hpar (k, C) hvC
      dsimp only at hpA hpB hpC
      omega
    rw [hsum_TE, hsum_Lift]
  rw [hbi]
  have hdisj_bi : Set.PairwiseDisjoint (Ttri : Set (Fin n × Fin n × Fin n))
      (fun t =>
        let Sij := (fac t.1 t.2.1).toFinset
        let Sjk := (fac t.2.1 t.2.2).toFinset
        let Ski := (fac t.2.2 t.1).toFinset
        ((Sij ∩ Ski).powerset ×ˢ ((Sij ∩ Sjk).powerset ×ˢ (Sjk ∩ Ski).powerset)).image
          (fun s => (t, s))) := by
    intro t1 _ t2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
    exact hne (congrArg Prod.fst heq).symm
  rw [Finset.sum_biUnion hdisj_bi, ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Ttri, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨hij, hjk, hwij, hwjk, hwki⟩ := ht
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp_rw [Finset.sum_product]
  simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_powerset_neg_one_pow_card, ← Finset.disjoint_iff_inter_eq_empty,
    Nat.disjoint_primeFactors hwij.ne' hwjk.ne',
    Nat.disjoint_primeFactors hwjk.ne' hwki.ne',
    Nat.disjoint_primeFactors hwki.ne' hwij.ne']
  simp only [← coprime_iff_disjoint_fac hge2 hcop hdvd hprime hwij hwki,
      ← coprime_iff_disjoint_fac hge2 hcop hdvd hprime hwij hwjk,
      ← coprime_iff_disjoint_fac hge2 hcop hdvd hprime hwjk hwki,
      Nat.coprime_comm (m := w t.1 t.2.1) (n := w t.2.2 t.1)]
  ring

/-! ### Part 3: Word-RAM execution helpers and universal simulator -/

lemma step_of_halted {p : List Instr} {M : ℕ} {s : Config} (h : s.halted = true) :
    step p M s = s := by
  unfold step
  simp [h]

lemma step_iterate_halted {p : List Instr} {M : ℕ} {s : Config} (h : s.halted = true) (k : ℕ) :
    (step p M)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_of_halted h]

lemma step_iterate_add {p : List Instr} {M : ℕ} (a b : ℕ) (s : Config) :
    (step p M)^[a + b] s = (step p M)^[b] ((step p M)^[a] s) := by
  rw [add_comm, Function.iterate_add_apply]

lemma pc_lt_of_eventually_halts {p : List Instr} {M : ℕ} {s : Config} {t : ℕ}
    (h0 : s.halted = false) (ht : ((step p M)^[t] s).halted = true) :
    s.pc < p.length := by
  by_contra hge
  have hnone : p[s.pc]? = none := List.getElem?_eq_none (by omega)
  have hfix : step p M s = s := by
    unfold step
    simp [h0, hnone]
  have hiter : ∀ k, (step p M)^[k] s = s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hiter t] at ht
  rw [h0] at ht
  exact Bool.false_ne_true ht

lemma first_halt {p : List Instr} {M : ℕ} {s : Config} {t : ℕ}
    (h0 : s.halted = false) (ht : ((step p M)^[t] s).halted = true) :
    ∃ t' < t,
      (∀ k ≤ t', ((step p M)^[k] s).halted = false) ∧
      p[((step p M)^[t'] s).pc]? = some .halt ∧
      (step p M)^[t] s = { (step p M)^[t'] s with halted := true } := by
  classical
  have hex : ∃ k, ((step p M)^[k] s).halted = true := ⟨t, ht⟩
  let m := Nat.find hex
  have hm_spec : ((step p M)^[m] s).halted = true := Nat.find_spec hex
  have hm_le : m ≤ t := Nat.find_min' hex ht
  have hm_ne0 : m ≠ 0 := by
    intro h
    rw [h] at hm_spec
    simp [h0] at hm_spec
  let t' := m - 1
  have ht'_lt : t' < t := by omega
  have hm_eq : m = t' + 1 := by omega
  have hfalse : ∀ k ≤ t', ((step p M)^[k] s).halted = false := by
    intro k hk
    have hlt : k < m := by omega
    have hne : ((step p M)^[k] s).halted ≠ true := Nat.find_min hex hlt
    cases hb : ((step p M)^[k] s).halted
    · rfl
    · exact (hne hb).elim
  have ht'_false : ((step p M)^[t'] s).halted = false := hfalse t' le_rfl
  set st := (step p M)^[t'] s
  have hstep_true : (step p M st).halted = true := by
    rw [hm_eq, Function.iterate_succ_apply'] at hm_spec
    exact hm_spec
  have hpc_halt : p[st.pc]? = some .halt := by
    have hst := hstep_true
    unfold step at hst
    rw [ht'_false] at hst
    simp only [Bool.false_eq_true, ↓reduceIte] at hst
    cases hget : p[st.pc]? with
    | none => rw [hget] at hst; simp [ht'_false] at hst
    | some instr =>
      rw [hget] at hst
      rcases instr with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ | _
      · simp [writeReg, ht'_false] at hst
      · simp [writeReg, ht'_false] at hst
      · simp [writeReg, ht'_false] at hst
      · simp at hst
      · simp at hst
      · simp at hst
      · rfl
  have hnext_eq : (step p M)^[t' + 1] s = { st with halted := true } := by
    rw [Function.iterate_succ_apply']
    change step p M st = { st with halted := true }
    unfold step
    simp [ht'_false, hpc_halt]
  have ht_eq : (step p M)^[t] s = { st with halted := true } := by
    have hsplit : t = (t' + 1) + (t - (t' + 1)) := by omega
    rw [hsplit, step_iterate_add, hnext_eq, step_iterate_halted rfl]
  exact ⟨t', ht'_lt, hfalse, hpc_halt, ht_eq⟩

lemma reg_mem_bound_step {p : List Instr} {M K : ℕ} {s : Config}
    (hMpos : 0 < M) (hMK : M ≤ K)
    (hreg : ∀ r, s.reg r < K) (hmem : ∀ a, s.mem a < K) :
    (∀ r, (step p M s).reg r < K) ∧ (∀ a, (step p M s).mem a < K) := by
  unfold step
  cases hh : s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hget : p[s.pc]? with
    | none => exact ⟨hreg, hmem⟩
    | some instr =>
      rcases instr with ⟨dst, val⟩ | ⟨op, dst, l, r0⟩ | ⟨dst, addr⟩ | ⟨addr, src⟩ | ⟨label⟩ | ⟨l, r0, label⟩ | _
      · refine ⟨fun r => ?_, hmem⟩
        dsimp only [writeReg]
        by_cases hrd : r = dst
        · subst hrd; simp only [Function.update_self]; exact lt_of_lt_of_le (Nat.mod_lt val hMpos) hMK
        · rw [Function.update_of_ne hrd]; exact hreg r
      · refine ⟨fun r => ?_, hmem⟩
        dsimp only [writeReg]
        by_cases hrd : r = dst
        · subst hrd
          simp only [Function.update_self]
          cases op with
          | add => exact lt_of_lt_of_le (Nat.mod_lt _ hMpos) hMK
          | sub => exact lt_of_lt_of_le (Nat.mod_lt _ hMpos) hMK
          | mul => exact lt_of_lt_of_le (Nat.mod_lt _ hMpos) hMK
          | div => exact lt_of_le_of_lt (Nat.div_le_self _ _) (hreg l)
          | rem => exact lt_of_le_of_lt (Nat.mod_le _ _) (hreg l)
        · rw [Function.update_of_ne hrd]; exact hreg r
      · refine ⟨fun r => ?_, hmem⟩
        dsimp only [writeReg]
        by_cases hrd : r = dst
        · subst hrd; simp only [Function.update_self]; exact hmem (s.reg addr)
        · rw [Function.update_of_ne hrd]; exact hreg r
      · refine ⟨hreg, fun a => ?_⟩
        dsimp only
        by_cases ha : a = s.reg addr
        · subst ha; simp only [Function.update_self]; exact hreg src
        · rw [Function.update_of_ne ha]; exact hmem a
      · exact ⟨hreg, hmem⟩
      · exact ⟨hreg, hmem⟩
      · exact ⟨hreg, hmem⟩
  · simp [hreg, hmem]

lemma reg_mem_bound_of_init {p : List Instr} {M K : ℕ} {s : Config}
    (hMpos : 0 < M) (hMK : M ≤ K)
    (hreg : ∀ r, s.reg r < K) (hmem : ∀ a, s.mem a < K) (t : ℕ) :
    (∀ r, ((step p M)^[t] s).reg r < K) ∧ (∀ a, ((step p M)^[t] s).mem a < K) := by
  induction t with
  | zero => exact ⟨hreg, hmem⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact reg_mem_bound_step hMpos hMK ih.1 ih.2

lemma exists_max_reg (p : List Instr) :
    ∃ R : ℕ, 0 < R ∧ ∀ i ∈ p,
      match i with
      | .const dst _ => dst < R
      | .calc _ dst l r => dst < R ∧ l < R ∧ r < R
      | .load dst addr => dst < R ∧ addr < R
      | .store addr src => addr < R ∧ src < R
      | .jump _ => True
      | .jumpLT l r _ => l < R ∧ r < R
      | .halt => True := by
  induction p with
  | nil => exact ⟨1, by omega, by simp⟩
  | cons hd tl ih =>
    obtain ⟨R, hRpos, htl⟩ := ih
    let need : ℕ :=
      match hd with
      | .const dst _ => dst + 1
      | .calc _ dst l r => max dst (max l r) + 1
      | .load dst addr => max dst addr + 1
      | .store addr src => max addr src + 1
      | .jump _ => 0
      | .jumpLT l r _ => max l r + 1
      | .halt => 0
    refine ⟨max R need, lt_of_lt_of_le hRpos (le_max_left _ _), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · cases i <;> dsimp only [need] <;> omega
    · have h := htl i hmem
      cases i <;> dsimp only at h ⊢ <;> omega

lemma flatMap_range_fixed {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hf : ∀ k < m, (f k).length = L) :
    ((List.range m).flatMap f).length = m * L ∧
      ∀ k < m, ∀ o < L, ((List.range m).flatMap f)[k * L + o]? = (f k)[o]? := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfm : ∀ k < m, (f k).length = L := fun k hk => hf k (Nat.lt_succ_of_lt hk)
    obtain ⟨hlen, hget⟩ := ih hfm
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen' : ((List.range m).flatMap f ++ f m).length = (m + 1) * L := by
      rw [List.length_append, hlen, hf m (Nat.lt_succ_self m)]
      ring
    refine ⟨hlen', ?_⟩
    intro k hk o ho
    by_cases hkm : k < m
    · have hlt : k * L + o < ((List.range m).flatMap f).length := by
        rw [hlen]
        have : k + 1 ≤ m := hkm
        calc
          k * L + o < k * L + L := Nat.add_lt_add_left ho _
          _ = (k + 1) * L := by ring
          _ ≤ m * L := Nat.mul_le_mul_right L this
      rw [List.getElem?_append_left hlt]
      exact hget k hkm o ho
    · have hkeq : k = m := by omega
      rw [hkeq]
      have hge : ((List.range m).flatMap f).length ≤ m * L + o := by
        rw [hlen]; omega
      rw [List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left]

lemma getElem?_append_slice {α : Type*} (pre mid suf : List α) :
    ∀ j < mid.length, (pre ++ mid ++ suf)[pre.length + j]? = mid[j]? := by
  intro j hj
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_append_left hj

lemma exists_sim_module (p : List Instr) (R rMin rBase rTmp pc0 exitPC : ℕ)
    (hp_regs : ∀ i ∈ p,
      match i with
      | .const dst _ => dst < R
      | .calc _ dst l r => dst < R ∧ l < R ∧ r < R
      | .load dst addr => dst < R ∧ addr < R
      | .store addr src => addr < R ∧ src < R
      | .jump _ => True
      | .jumpLT l r _ => l < R ∧ r < R
      | .halt => True)
    (hrMin : R ≤ rMin) (hrBase : R ≤ rBase) (hrTmp : R ≤ rTmp)
    (hMinTmp : rMin ≠ rTmp) (hBaseTmp : rBase ≠ rTmp) :
    ∃ code : List Instr, code.length = p.length * 10 ∧
      ∀ (Q : List Instr) (M_in M_out BASE K : ℕ),
        (∀ j < code.length, Q[pc0 + j]? = code[j]?) →
        0 < M_in → M_in ∣ M_out → M_in ≤ K → BASE + K < M_out → K + M_in < M_out →
        ∀ (s0 : Config) (t : ℕ) (S0 : Config),
          s0.halted = false →
          (∀ r, s0.reg r < K) →
          (∀ a, s0.mem a < K) →
          ((step p M_in)^[t] s0).halted = true →
          S0.halted = false →
          S0.pc = pc0 + s0.pc * 10 →
          S0.reg rMin = M_in →
          S0.reg rBase = BASE →
          (∀ r < R, S0.reg r = s0.reg r) →
          (∀ a, S0.mem (BASE + a) = s0.mem a) →
          ∃ δ : ℕ, δ ≤ 5 * t ∧
            ((step Q M_out)^[δ] S0).halted = false ∧
            ((step Q M_out)^[δ] S0).pc = exitPC ∧
            (∀ r < R, ((step Q M_out)^[δ] S0).reg r = ((step p M_in)^[t] s0).reg r) ∧
            (∀ a, ((step Q M_out)^[δ] S0).mem (BASE + a) = ((step p M_in)^[t] s0).mem a) ∧
            (∀ r, R ≤ r → r ≠ rTmp → ((step Q M_out)^[δ] S0).reg r = S0.reg r) := by
  let targetPC (label : ℕ) : ℕ :=
    if label < p.length then pc0 + label * 10 else pc0 + p.length * 10
  let compileOne (k : ℕ) (instr : Instr) : List Instr :=
    let nxt := pc0 + (k + 1) * 10
    let blk := pc0 + k * 10
    match instr with
    | .const dst val =>
        [.const dst val, .calc .rem dst dst rMin,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .calc .add dst l r =>
        [.calc .add dst l r, .calc .rem dst dst rMin,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .calc .mul dst l r =>
        [.calc .mul dst l r, .calc .rem dst dst rMin,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .calc .div dst l r =>
        [.calc .div dst l r,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .calc .rem dst l r =>
        [.calc .rem dst l r,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .calc .sub dst l r =>
        [.calc .add rTmp l rMin,
         .jumpLT rTmp r (blk + 6),
         .calc .sub rTmp rTmp r,
         .calc .rem dst rTmp rMin,
         .jump nxt,
         .jump nxt,
         .const dst 0,
         .jump nxt,
         .jump nxt,
         .jump nxt]
    | .load dst addr =>
        [.calc .add rTmp addr rBase, .load dst rTmp,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .store addr src =>
        [.calc .add rTmp addr rBase, .store rTmp src,
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .jump label =>
        [.jump (targetPC label),
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .jumpLT l r label =>
        [.jumpLT l r (targetPC label),
         .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt, .jump nxt]
    | .halt =>
        [.jump exitPC,
         .jump exitPC, .jump exitPC, .jump exitPC, .jump exitPC,
         .jump exitPC, .jump exitPC, .jump exitPC, .jump exitPC, .jump exitPC]
  have hlen_one : ∀ k < p.length, (compileOne k (p.getD k .halt)).length = 10 := by
    intro k _
    rcases p.getD k .halt with ⟨_, _⟩ | ⟨op, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ | _
    · rfl
    · cases op <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  let code : List Instr := (List.range p.length).flatMap (fun k => compileOne k (p.getD k .halt))
  obtain ⟨hcode_len, hcode_get⟩ := flatMap_range_fixed p.length 10 (fun k => compileOne k (p.getD k .halt)) hlen_one
  refine ⟨code, hcode_len, ?_⟩
  intro Q M_in M_out BASE K hQ hMin_pos hdvd hMinK hBK hKM s0 t S0
    hs0_h hs0_reg hs0_mem ht_halt hS0_h hS0_pc hS0_min hS0_base hS0_reg hS0_mem
  have hQ_at : ∀ k < p.length, ∀ o < 10,
      Q[pc0 + k * 10 + o]? = (compileOne k (p.getD k .halt))[o]? := by
    intro k hk o ho
    have hlt : k * 10 + o < code.length := by rw [hcode_len]; omega
    rw [Nat.add_assoc, hQ (k * 10 + o) hlt, hcode_get k hk o ho]
  -- Single non-halting step simulation lemma
  have hstep1 : ∀ (s S : Config),
      s.halted = false →
      (∀ r, s.reg r < K) →
      (∀ a, s.mem a < K) →
      s.pc < p.length →
      p[s.pc]? ≠ some .halt →
      (step p M_in s).pc < p.length →
      S.halted = false →
      S.pc = pc0 + s.pc * 10 →
      S.reg rMin = M_in →
      S.reg rBase = BASE →
      (∀ r < R, S.reg r = s.reg r) →
      (∀ a, S.mem (BASE + a) = s.mem a) →
      ∃ δ : ℕ, δ ≤ 5 ∧
        ((step Q M_out)^[δ] S).halted = false ∧
        ((step Q M_out)^[δ] S).pc = pc0 + (step p M_in s).pc * 10 ∧
        (∀ r < R, ((step Q M_out)^[δ] S).reg r = (step p M_in s).reg r) ∧
        (∀ a, ((step Q M_out)^[δ] S).mem (BASE + a) = (step p M_in s).mem a) ∧
        (∀ r, R ≤ r → r ≠ rTmp → ((step Q M_out)^[δ] S).reg r = S.reg r) := by
    intro s S hs_h hs_reg hs_mem hpc_lt hne_halt hnext_lt hS_h hS_pc hS_min hS_base hS_reg hS_mem
    have hget_some : p[s.pc]? = some (p[s.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
    have hgetD_eq : p.getD s.pc .halt = p[s.pc]'hpc_lt := by
      simp [List.getD, hget_some]
    have hinstr_mem : p[s.pc]'hpc_lt ∈ p := List.getElem_mem hpc_lt
    have hregs_ok := hp_regs (p[s.pc]'hpc_lt) hinstr_mem
    have hQ_o : ∀ o < 10, Q[pc0 + s.pc * 10 + o]? = (compileOne s.pc (p[s.pc]'hpc_lt))[o]? := by
      intro o ho
      rw [hQ_at s.pc hpc_lt o ho, hgetD_eq]
    rcases hin : p[s.pc]'hpc_lt with ⟨dst, val⟩ | ⟨op, dst, l, r0⟩ | ⟨dst, addr⟩ | ⟨addr, src⟩ | ⟨label⟩ | ⟨l, r0, label⟩ | _
    · -- const
      rw [hin] at hregs_ok hQ_o hget_some
      have hstep_s : step p M_in s = writeReg s dst (val % M_in) := by
        unfold step; simp [hs_h, hget_some]
      have hdst_lt : dst < R := hregs_ok
      have hdst_min : dst ≠ rMin := by omega
      have hq0 : Q[pc0 + s.pc * 10]? = some (.const dst val) := by simpa [compileOne] using hQ_o 0 (by omega)
      have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.calc .rem dst dst rMin) := by simpa [compileOne] using hQ_o 1 (by omega)
      have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 2 (by omega)
      refine ⟨3, by omega, ?_⟩
      rw [hstep_s]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
        hS_h, hS_pc, hq0, hq1, hq2, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Function.update_of_ne hdst_min.symm, hS_min, Nat.mod_mod_of_dvd val hdvd]
      refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr _ => ?_⟩
      · by_cases hrd : r = dst
        · subst hrd; simp
        · simp [Function.update_of_ne hrd, hS_reg r hr]
      · have hrd : r ≠ dst := by omega
        simp [Function.update_of_ne hrd]
    · -- calc
      rw [hin] at hregs_ok hQ_o hget_some
      have hstep_s : step p M_in s = writeReg s dst (wordOp M_in op (s.reg l) (s.reg r0)) := by
        unfold step; simp [hs_h, hget_some]
      obtain ⟨hdst_lt, hl_lt, hr0_lt⟩ := hregs_ok
      have hdst_min : dst ≠ rMin := by omega
      have hr0_tmp : r0 ≠ rTmp := by omega
      cases op with
      | add =>
        have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .add dst l r0) := by simpa [compileOne] using hQ_o 0 (by omega)
        have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.calc .rem dst dst rMin) := by simpa [compileOne] using hQ_o 1 (by omega)
        have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 2 (by omega)
        refine ⟨3, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
          hS_h, hS_pc, hq0, hq1, hq2, Bool.false_eq_true, ↓reduceIte, Function.update_self,
          Function.update_of_ne hdst_min.symm, hS_min, hS_reg l hl_lt, hS_reg r0 hr0_lt,
          Nat.mod_mod_of_dvd _ hdvd]
        refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr _ => ?_⟩
        · by_cases hrd : r = dst
          · subst hrd; simp
          · simp [Function.update_of_ne hrd, hS_reg r hr]
        · have hrd : r ≠ dst := by omega
          simp [Function.update_of_ne hrd]
      | mul =>
        have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .mul dst l r0) := by simpa [compileOne] using hQ_o 0 (by omega)
        have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.calc .rem dst dst rMin) := by simpa [compileOne] using hQ_o 1 (by omega)
        have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 2 (by omega)
        refine ⟨3, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
          hS_h, hS_pc, hq0, hq1, hq2, Bool.false_eq_true, ↓reduceIte, Function.update_self,
          Function.update_of_ne hdst_min.symm, hS_min, hS_reg l hl_lt, hS_reg r0 hr0_lt,
          Nat.mod_mod_of_dvd _ hdvd]
        refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr _ => ?_⟩
        · by_cases hrd : r = dst
          · subst hrd; simp
          · simp [Function.update_of_ne hrd, hS_reg r hr]
        · have hrd : r ≠ dst := by omega
          simp [Function.update_of_ne hrd]
      | div =>
        have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .div dst l r0) := by simpa [compileOne] using hQ_o 0 (by omega)
        have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 1 (by omega)
        refine ⟨2, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
          hS_h, hS_pc, hq0, hq1, Bool.false_eq_true, ↓reduceIte,
          hS_reg l hl_lt, hS_reg r0 hr0_lt]
        refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr _ => ?_⟩
        · by_cases hrd : r = dst
          · subst hrd; simp
          · simp [Function.update_of_ne hrd, hS_reg r hr]
        · have hrd : r ≠ dst := by omega
          simp [Function.update_of_ne hrd]
      | rem =>
        have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .rem dst l r0) := by simpa [compileOne] using hQ_o 0 (by omega)
        have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 1 (by omega)
        refine ⟨2, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
          hS_h, hS_pc, hq0, hq1, Bool.false_eq_true, ↓reduceIte,
          hS_reg l hl_lt, hS_reg r0 hr0_lt]
        refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr _ => ?_⟩
        · by_cases hrd : r = dst
          · subst hrd; simp
          · simp [Function.update_of_ne hrd, hS_reg r hr]
        · have hrd : r ≠ dst := by omega
          simp [Function.update_of_ne hrd]
      | sub =>
        have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .add rTmp l rMin) := by simpa [compileOne] using hQ_o 0 (by omega)
        have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.jumpLT rTmp r0 (pc0 + s.pc * 10 + 6)) := by simpa [compileOne] using hQ_o 1 (by omega)
        have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.calc .sub rTmp rTmp r0) := by simpa [compileOne] using hQ_o 2 (by omega)
        have hq3 : Q[pc0 + s.pc * 10 + 3]? = some (.calc .rem dst rTmp rMin) := by simpa [compileOne] using hQ_o 3 (by omega)
        have hq4 : Q[pc0 + s.pc * 10 + 4]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 4 (by omega)
        have hq6 : Q[pc0 + s.pc * 10 + 6]? = some (.const dst 0) := by simpa [compileOne] using hQ_o 6 (by omega)
        have hq7 : Q[pc0 + s.pc * 10 + 7]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 7 (by omega)
        have hsum_lt : s.reg l + M_in < M_out := by
          have := hs_reg l
          omega
        have hmod_sum : (s.reg l + M_in) % M_out = s.reg l + M_in := Nat.mod_eq_of_lt hsum_lt
        by_cases hlt_sub : s.reg l + M_in < s.reg r0
        · refine ⟨4, by omega, ?_⟩
          have hzero : (s.reg l + M_in - s.reg r0) % M_in = 0 := by
            have : s.reg l + M_in - s.reg r0 = 0 := by omega
            simp [this]
          rw [hstep_s]
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
            hS_h, hS_pc, hq0, hq1, hq6, hq7, Bool.false_eq_true, ↓reduceIte, Function.update_self,
            Function.update_of_ne hr0_tmp, hS_min, hS_reg l hl_lt, hS_reg r0 hr0_lt,
            hmod_sum, hlt_sub, Nat.zero_mod, hzero]
          refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr hrt => ?_⟩
          · by_cases hrd : r = dst
            · subst hrd; simp
            · have hrt' : r ≠ rTmp := by omega
              simp [Function.update_of_ne hrd, Function.update_of_ne hrt', hS_reg r hr]
          · have hrd : r ≠ dst := by omega
            simp [Function.update_of_ne hrd, Function.update_of_ne hrt]
        · refine ⟨5, by omega, ?_⟩
          have hsub_exact : (s.reg l + M_in + M_out - s.reg r0) % M_out = s.reg l + M_in - s.reg r0 := by
            have h1 : s.reg l + M_in + M_out - s.reg r0 = (s.reg l + M_in - s.reg r0) + M_out := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hstep_s]
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
            hS_h, hS_pc, hq0, hq1, hq2, hq3, hq4, Bool.false_eq_true, ↓reduceIte, Function.update_self,
            Function.update_of_ne hr0_tmp, Function.update_of_ne hMinTmp, hS_min,
            hS_reg l hl_lt, hS_reg r0 hr0_lt, hmod_sum, hlt_sub, hsub_exact]
          refine ⟨trivial, trivial, fun r hr => ?_, hS_mem, fun r hr hrt => ?_⟩
          · by_cases hrd : r = dst
            · subst hrd; simp
            · have hrt' : r ≠ rTmp := by omega
              simp [Function.update_of_ne hrd, Function.update_of_ne hrt', hS_reg r hr]
          · have hrd : r ≠ dst := by omega
            simp [Function.update_of_ne hrd, Function.update_of_ne hrt]
    · -- load
      rw [hin] at hregs_ok hQ_o hget_some
      have hstep_s : step p M_in s = writeReg s dst (s.mem (s.reg addr)) := by
        unfold step; simp [hs_h, hget_some]
      obtain ⟨hdst_lt, haddr_lt⟩ := hregs_ok
      have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .add rTmp addr rBase) := by simpa [compileOne] using hQ_o 0 (by omega)
      have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.load dst rTmp) := by simpa [compileOne] using hQ_o 1 (by omega)
      have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 2 (by omega)
      have haddr_sum : (s.reg addr + BASE) % M_out = BASE + s.reg addr := by
        have := hs_reg addr
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      refine ⟨3, by omega, ?_⟩
      rw [hstep_s]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
        hS_h, hS_pc, hq0, hq1, hq2, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        hS_base, hS_reg addr haddr_lt, haddr_sum, hS_mem]
      refine ⟨trivial, trivial, fun r hr => ?_, fun _ => trivial, fun r hr hrt => ?_⟩
      · by_cases hrd : r = dst
        · subst hrd; simp
        · have hrt' : r ≠ rTmp := by omega
          simp [Function.update_of_ne hrd, Function.update_of_ne hrt', hS_reg r hr]
      · have hrd : r ≠ dst := by omega
        simp [Function.update_of_ne hrd, Function.update_of_ne hrt]
    · -- store
      rw [hin] at hregs_ok hQ_o hget_some
      have hstep_s : step p M_in s = { s with pc := s.pc + 1, mem := Function.update s.mem (s.reg addr) (s.reg src) } := by
        unfold step; simp [hs_h, hget_some]
      obtain ⟨haddr_lt, hsrc_lt⟩ := hregs_ok
      have hsrc_tmp : src ≠ rTmp := by omega
      have hq0 : Q[pc0 + s.pc * 10]? = some (.calc .add rTmp addr rBase) := by simpa [compileOne] using hQ_o 0 (by omega)
      have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.store rTmp src) := by simpa [compileOne] using hQ_o 1 (by omega)
      have hq2 : Q[pc0 + s.pc * 10 + 2]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by simpa [compileOne] using hQ_o 2 (by omega)
      have haddr_sum : (s.reg addr + BASE) % M_out = BASE + s.reg addr := by
        have := hs_reg addr
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      refine ⟨3, by omega, ?_⟩
      rw [hstep_s]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
        hS_h, hS_pc, hq0, hq1, hq2, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Function.update_of_ne hsrc_tmp, hS_base, hS_reg addr haddr_lt, hS_reg src hsrc_lt,
        haddr_sum]
      refine ⟨trivial, trivial, fun r hr => ?_, fun a => ?_, fun r hr hrt => ?_⟩
      · have hrt' : r ≠ rTmp := by omega
        simp [Function.update_of_ne hrt', hS_reg r hr]
      · by_cases ha : a = s.reg addr
        · subst ha; simp
        · have hba : BASE + a ≠ BASE + s.reg addr := by omega
          simp [Function.update_of_ne ha, Function.update_of_ne hba, hS_mem a]
      · simp [Function.update_of_ne hrt]
    · -- jump
      rw [hin] at hQ_o hget_some
      have hstep_s : step p M_in s = { s with pc := label } := by
        unfold step; simp [hs_h, hget_some]
      have hlabel_lt : label < p.length := by rw [hstep_s] at hnext_lt; exact hnext_lt
      have hq0 : Q[pc0 + s.pc * 10]? = some (.jump (pc0 + label * 10)) := by
        simpa [compileOne, targetPC, hlabel_lt] using hQ_o 0 (by omega)
      refine ⟨1, by omega, ?_⟩
      rw [hstep_s]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step,
        hS_h, hS_pc, hq0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, hS_reg, hS_mem, fun _ _ _ => trivial⟩
    · -- jumpLT
      rw [hin] at hregs_ok hQ_o hget_some
      have hstep_s : step p M_in s = { s with pc := if s.reg l < s.reg r0 then label else s.pc + 1 } := by
        unfold step; simp [hs_h, hget_some]
      obtain ⟨hl_lt, hr0_lt⟩ := hregs_ok
      have hq0 : Q[pc0 + s.pc * 10]? = some (.jumpLT l r0 (targetPC label)) := by
        simpa [compileOne] using hQ_o 0 (by omega)
      have hq1 : Q[pc0 + s.pc * 10 + 1]? = some (.jump (pc0 + (s.pc + 1) * 10)) := by
        simpa [compileOne] using hQ_o 1 (by omega)
      by_cases hlt : s.reg l < s.reg r0
      · have hlabel_lt : label < p.length := by
          rw [hstep_s] at hnext_lt; simpa [hlt] using hnext_lt
        refine ⟨1, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step,
          hS_h, hS_pc, hq0, Bool.false_eq_true, ↓reduceIte, hS_reg l hl_lt, hS_reg r0 hr0_lt,
          hlt, targetPC, hlabel_lt]
        exact ⟨trivial, trivial, hS_reg, hS_mem, fun _ _ _ => trivial⟩
      · refine ⟨2, by omega, ?_⟩
        rw [hstep_s]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step,
          hS_h, hS_pc, hq0, hq1, Bool.false_eq_true, ↓reduceIte, hS_reg l hl_lt, hS_reg r0 hr0_lt,
          hlt]
        exact ⟨trivial, trivial, hS_reg, hS_mem, fun _ _ _ => trivial⟩
    · -- halt
      rw [hin] at hget_some
      exact (hne_halt hget_some).elim
  -- Multi-step simulation up to first_halt
  obtain ⟨t', ht'_lt, hfalse, hpc_halt, ht_eq⟩ := first_halt hs0_h ht_halt
  have hprefix : ∀ k ≤ t',
      ∃ δ : ℕ, δ ≤ 5 * k ∧
        ((step Q M_out)^[δ] S0).halted = false ∧
        ((step Q M_out)^[δ] S0).pc = pc0 + ((step p M_in)^[k] s0).pc * 10 ∧
        (∀ r < R, ((step Q M_out)^[δ] S0).reg r = ((step p M_in)^[k] s0).reg r) ∧
        (∀ a, ((step Q M_out)^[δ] S0).mem (BASE + a) = ((step p M_in)^[k] s0).mem a) ∧
        (∀ r, R ≤ r → r ≠ rTmp → ((step Q M_out)^[δ] S0).reg r = S0.reg r) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨0, by omega, hS0_h, hS0_pc, hS0_reg, hS0_mem, fun _ _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨δ1, hδ1_le, hS1_h, hS1_pc, hS1_reg, hS1_mem, hS1_hi⟩ := ih (by omega)
      set sk := (step p M_in)^[k] s0
      set Sk := (step Q M_out)^[δ1] S0
      have hsk_next : step p M_in sk = (step p M_in)^[k + 1] s0 :=
        (Function.iterate_succ_apply' (step p M_in) k s0).symm
      have hsk_h : sk.halted = false := hfalse k (by omega)
      have hsk_bd := reg_mem_bound_of_init (p := p) hMin_pos hMinK hs0_reg hs0_mem k
      have hsk_halts : ((step p M_in)^[t - k] sk).halted = true := by
        have : k + (t - k) = t := by omega
        rw [← step_iterate_add, this]; exact ht_halt
      have hsk_pc : sk.pc < p.length := pc_lt_of_eventually_halts hsk_h hsk_halts
      have hsk_ne_halt : p[sk.pc]? ≠ some .halt := by
        intro hh
        have hstep_h : ((step p M_in)^[k + 1] s0).halted = true := by
          rw [← hsk_next]
          unfold step
          simp [hsk_h, hh]
        have hf := hfalse (k + 1) hk
        rw [hf] at hstep_h
        exact Bool.false_ne_true hstep_h
      have hnext_halts : ((step p M_in)^[t - (k + 1)] (step p M_in sk)).halted = true := by
        rw [hsk_next, ← step_iterate_add]
        have : (k + 1) + (t - (k + 1)) = t := by omega
        rw [this]; exact ht_halt
      have hnext_h : (step p M_in sk).halted = false := by
        rw [hsk_next]; exact hfalse (k + 1) hk
      have hnext_pc : (step p M_in sk).pc < p.length :=
        pc_lt_of_eventually_halts hnext_h hnext_halts
      have hSk_min : Sk.reg rMin = M_in := by rw [hS1_hi rMin hrMin hMinTmp, hS0_min]
      have hSk_base : Sk.reg rBase = BASE := by rw [hS1_hi rBase hrBase hBaseTmp, hS0_base]
      obtain ⟨δ2, hδ2_le, h2_h, h2_pc, h2_reg, h2_mem, h2_hi⟩ :=
        hstep1 sk Sk hsk_h hsk_bd.1 hsk_bd.2 hsk_pc hsk_ne_halt hnext_pc
          hS1_h hS1_pc hSk_min hSk_base hS1_reg hS1_mem
      refine ⟨δ1 + δ2, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [step_iterate_add]; exact h2_h
      · rw [step_iterate_add, Function.iterate_succ_apply']; exact h2_pc
      · intro r hr; rw [step_iterate_add, Function.iterate_succ_apply']; exact h2_reg r hr
      · intro a; rw [step_iterate_add, Function.iterate_succ_apply']; exact h2_mem a
      · intro r hr hrt
        rw [step_iterate_add, h2_hi r hr hrt, hS1_hi r hr hrt]
  obtain ⟨δ1, hδ1_le, hSt_h, hSt_pc, hSt_reg, hSt_mem, hSt_hi⟩ := hprefix t' le_rfl
  set st' := (step p M_in)^[t'] s0
  have hst'_pc : st'.pc < p.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hpc_halt
    simp at hpc_halt
  have hgetD_halt : p.getD st'.pc .halt = .halt := by
    simp [List.getD, hpc_halt]
  have hq_halt : Q[pc0 + st'.pc * 10]? = some (.jump exitPC) := by
    have := hQ_at st'.pc hst'_pc 0 (by omega)
    rw [hgetD_halt] at this
    simpa [compileOne] using this
  refine ⟨δ1 + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_iterate_add]
    simp [step, hSt_h, hSt_pc, hq_halt]
  · rw [step_iterate_add]
    simp [step, hSt_h, hSt_pc, hq_halt]
  · intro r hr
    rw [step_iterate_add, ht_eq]
    simp only [Function.iterate_one, step, hSt_h, hSt_pc, hq_halt, Bool.false_eq_true, ↓reduceIte]
    exact hSt_reg r hr
  · intro a
    rw [step_iterate_add, ht_eq]
    simp only [Function.iterate_one, step, hSt_h, hSt_pc, hq_halt, Bool.false_eq_true, ↓reduceIte]
    exact hSt_mem a
  · intro r hr hrt
    rw [step_iterate_add]
    simp only [Function.iterate_one, step, hSt_h, hSt_pc, hq_halt, Bool.false_eq_true, ↓reduceIte]
    exact hSt_hi r hr hrt

/-! ### Part 4: Boot, power-computation, register-clearing, and base-addition gadgets -/

lemma exec_boot (rP rN3 rTwo rTmp : ℕ)
    (hPN : rP ≠ rN3) (hPT : rP ≠ rTwo)
    (hNT : rN3 ≠ rTwo) (hNtmp : rN3 ≠ rTmp) :
    ∃ code : List Instr, code.length = 10 ∧
      ∀ (Q : List Instr) (M n : ℕ) (S0 : Config),
        (∀ j < 10, Q[j]? = code[j]?) →
        S0.halted = false →
        S0.pc = 0 →
        S0.mem 0 = n →
        2 ^ ((n + 2).log2 + 1) < M →
        n + 3 < M →
        ∃ δ : ℕ, δ ≤ 3 * (n + 2) + 11 ∧
          ((step Q M)^[δ] S0).halted = false ∧
          ((step Q M)^[δ] S0).pc = 10 ∧
          ((step Q M)^[δ] S0).reg rP = 2 ^ ((n + 2).log2 + 1) ∧
          ((step Q M)^[δ] S0).mem = S0.mem ∧
          (∀ r, r ≠ rP → r ≠ rN3 → r ≠ rTwo → r ≠ rTmp → ((step Q M)^[δ] S0).reg r = S0.reg r) := by
  let code : List Instr :=
    [.const rTmp 0,
     .load rN3 rTmp,
     .const rTmp 3,
     .calc .add rN3 rN3 rTmp,
     .const rP 1,
     .const rTwo 2,
     .jumpLT rP rN3 8,
     .jump 10,
     .calc .mul rP rP rTwo,
     .jump 6]
  refine ⟨code, rfl, ?_⟩
  intro Q M n S0 hQ hS0_h hS0_pc hmem0 hP_lt hn3_lt
  have hM4 : 4 ≤ M := by
    have hlog1 : 1 ≤ (n + 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have : 2 ^ 2 ≤ 2 ^ ((n + 2).log2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq0 : Q[0]? = some (.const rTmp 0) := hQ 0 (by omega)
  have hq1 : Q[1]? = some (.load rN3 rTmp) := hQ 1 (by omega)
  have hq2 : Q[2]? = some (.const rTmp 3) := hQ 2 (by omega)
  have hq3 : Q[3]? = some (.calc .add rN3 rN3 rTmp) := hQ 3 (by omega)
  have hq4 : Q[4]? = some (.const rP 1) := hQ 4 (by omega)
  have hq5 : Q[5]? = some (.const rTwo 2) := hQ 5 (by omega)
  have hq6 : Q[6]? = some (.jumpLT rP rN3 8) := hQ 6 (by omega)
  have hq7 : Q[7]? = some (.jump 10) := hQ 7 (by omega)
  have hq8 : Q[8]? = some (.calc .mul rP rP rTwo) := hQ 8 (by omega)
  have hq9 : Q[9]? = some (.jump 6) := hQ 9 (by omega)
  set S6 := (step Q M)^[6] S0
  have hS6 : S6.halted = false ∧ S6.pc = 6 ∧ S6.reg rP = 1 ∧ S6.reg rN3 = n + 3 ∧
      S6.reg rTwo = 2 ∧ S6.mem = S0.mem ∧
      (∀ r, r ≠ rP → r ≠ rN3 → r ≠ rTwo → r ≠ rTmp → S6.reg r = S0.reg r) := by
    simp only [S6, Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
      hS0_h, hS0_pc, hq0, hq1, hq2, hq3, hq4, hq5, Bool.false_eq_true, ↓reduceIte,
      Function.update_self, Function.update_of_ne hNtmp,
      Function.update_of_ne hPN.symm, Function.update_of_ne hPT,
      Function.update_of_ne hNT,
      Nat.zero_mod, hmem0, Nat.mod_eq_of_lt (by omega : 3 < M),
      Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 < M),
      Nat.mod_eq_of_lt hn3_lt]
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun r h1 h2 h3 h4 => ?_⟩
    simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
  have hloop : ∀ k ≤ (n + 2).log2 + 1,
      let Sk := (step Q M)^[3 * k] S6
      Sk.halted = false ∧ Sk.pc = 6 ∧ Sk.reg rP = 2 ^ k ∧ Sk.reg rN3 = n + 3 ∧
      Sk.reg rTwo = 2 ∧ Sk.mem = S0.mem ∧
      (∀ r, r ≠ rP → r ≠ rN3 → r ≠ rTwo → r ≠ rTmp → Sk.reg r = S0.reg r) := by
    intro k hk
    induction k with
    | zero => simpa using hS6
    | succ k ih =>
      obtain ⟨h_h, h_pc, h_P, h_N3, h_Two, h_mem, h_oth⟩ := ih (by omega)
      have hpow_le : 2 ^ k ≤ n + 2 := by
        have h1 : 2 ^ k ≤ 2 ^ (n + 2).log2 := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h1 (Nat.log2_self_le (by omega))
      have hlt_loop : 2 ^ k < n + 3 := by omega
      have hmul_lt : 2 ^ k * 2 < M := by
        have : 2 ^ (k + 1) ≤ 2 ^ ((n + 2).log2 + 1) := Nat.pow_le_pow_right (by omega) hk
        rw [pow_succ] at this
        omega
      have hstep3 : (step Q M)^[3 * (k + 1)] S6 = (step Q M)^[3] ((step Q M)^[3 * k] S6) := by
        have : 3 * (k + 1) = 3 * k + 3 := by ring
        rw [this, step_iterate_add]
      dsimp only
      rw [hstep3]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, writeReg, wordOp,
        h_h, h_pc, hq6, hq8, hq9, Bool.false_eq_true, ↓reduceIte,
        h_P, h_N3, h_Two, hlt_loop, Function.update_self,
        Function.update_of_ne hPN.symm, Function.update_of_ne hPT.symm,
        Nat.mod_eq_of_lt hmul_lt, pow_succ]
      refine ⟨trivial, trivial, trivial, trivial, trivial, h_mem, fun r h1 h2 h3 h4 => ?_⟩
      rw [Function.update_of_ne h1]
      exact h_oth r h1 h2 h3 h4
  set L := (n + 2).log2 + 1
  obtain ⟨hL_h, hL_pc, hL_P, hL_N3, hL_Two, hL_mem, hL_oth⟩ := hloop L le_rfl
  have hnot_lt : ¬ (2 ^ L < n + 3) := by
    have : n + 2 < 2 ^ L := Nat.lt_log2_self
    omega
  have hlog_le : L ≤ n + 2 := by
    have h1 : (n + 2).log2 < n + 2 := (Nat.log2_lt (by omega)).mpr (Nat.lt_two_pow_self)
    omega
  refine ⟨6 + 3 * L + 2, by omega, ?_⟩
  have hsplit : (step Q M)^[6 + 3 * L + 2] S0 = (step Q M)^[2] ((step Q M)^[3 * L] S6) := by
    rw [step_iterate_add (6 + 3 * L) 2, step_iterate_add 6 (3 * L)]
  rw [hsplit]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step,
    hL_h, hL_pc, hq6, hq7, hL_P, hL_N3, hnot_lt, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, hL_mem, hL_oth⟩

lemma exec_setPow (rMin rP pc0 k : ℕ) (hMP : rMin ≠ rP) :
    ∃ code : List Instr, code.length = k + 1 ∧
      ∀ (Q : List Instr) (M P : ℕ) (S0 : Config),
        (∀ j < k + 1, Q[pc0 + j]? = code[j]?) →
        S0.halted = false →
        S0.pc = pc0 →
        S0.reg rP = P →
        1 ≤ P →
        P ^ k < M →
        let S1 := (step Q M)^[k + 1] S0
        S1.halted = false ∧ S1.pc = pc0 + (k + 1) ∧
          S1.reg rMin = P ^ k ∧ S1.mem = S0.mem ∧
          (∀ r, r ≠ rMin → S1.reg r = S0.reg r) := by
  let code : List Instr := .const rMin 1 :: List.replicate k (.calc .mul rMin rMin rP)
  have hlen : code.length = k + 1 := by simp [code]
  refine ⟨code, hlen, ?_⟩
  intro Q M P S0 hQ hS0_h hS0_pc hS0_P hP1 hPk_lt
  have h1M : 1 < M := by
    have : 1 ≤ P ^ k := Nat.one_le_pow k P hP1
    omega
  have hq0 : Q[pc0]? = some (.const rMin 1) := by simpa [code] using hQ 0 (by omega)
  set S1 := step Q M S0
  have hS1 : S1.halted = false ∧ S1.pc = pc0 + 1 ∧ S1.reg rMin = 1 ∧ S1.reg rP = P ∧
      S1.mem = S0.mem ∧ (∀ r, r ≠ rMin → S1.reg r = S0.reg r) := by
    simp only [S1, step, writeReg, hS0_h, hS0_pc, hq0, Bool.false_eq_true, ↓reduceIte,
      Function.update_self, Function.update_of_ne hMP.symm, hS0_P, Nat.mod_eq_of_lt h1M]
    exact ⟨trivial, trivial, trivial, trivial, trivial, fun r hr => Function.update_of_ne hr _ _⟩
  have hloop : ∀ j ≤ k,
      let Sj := (step Q M)^[j] S1
      Sj.halted = false ∧ Sj.pc = pc0 + 1 + j ∧ Sj.reg rMin = P ^ j ∧ Sj.reg rP = P ∧
      Sj.mem = S0.mem ∧ (∀ r, r ≠ rMin → Sj.reg r = S0.reg r) := by
    intro j hj
    induction j with
    | zero => simpa using hS1
    | succ j ih =>
      obtain ⟨h_h, h_pc, h_min, h_P, h_mem, h_oth⟩ := ih (by omega)
      have hqj : Q[pc0 + 1 + j]? = some (.calc .mul rMin rMin rP) := by
        have := hQ (j + 1) (by omega)
        have heq : pc0 + (j + 1) = pc0 + 1 + j := by omega
        rw [heq] at this
        simpa [code, List.getElem?_replicate, show j < k by omega] using this
      have hmul_lt : P ^ j * P < M := by
        rw [← pow_succ]
        exact lt_of_le_of_lt (Nat.pow_le_pow_right hP1 hj) hPk_lt
      dsimp only
      rw [Function.iterate_succ_apply']
      simp only [step, writeReg, wordOp, h_h, h_pc, hqj, Bool.false_eq_true, ↓reduceIte,
        h_min, h_P, Function.update_self, Function.update_of_ne hMP.symm,
        Nat.mod_eq_of_lt hmul_lt, pow_succ]
      refine ⟨trivial, by omega, trivial, trivial, h_mem, fun r hr => ?_⟩
      rw [Function.update_of_ne hr]
      exact h_oth r hr
  have hstep_split : (step Q M)^[k + 1] S0 = (step Q M)^[k] S1 := by
    rw [add_comm, step_iterate_add, Function.iterate_one]
  dsimp only
  rw [hstep_split]
  obtain ⟨h_h, h_pc, h_min, _, h_mem, h_oth⟩ := hloop k le_rfl
  exact ⟨h_h, by omega, h_min, h_mem, h_oth⟩

lemma exec_clearRegs (R pc0 : ℕ) :
    ∃ code : List Instr, code.length = R ∧
      ∀ (Q : List Instr) (M : ℕ) (S0 : Config),
        (∀ j < R, Q[pc0 + j]? = code[j]?) →
        S0.halted = false →
        S0.pc = pc0 →
        0 < M →
        let S1 := (step Q M)^[R] S0
        S1.halted = false ∧ S1.pc = pc0 + R ∧
          (∀ r < R, S1.reg r = 0) ∧ S1.mem = S0.mem ∧
          (∀ r ≥ R, S1.reg r = S0.reg r) := by
  let code : List Instr := (List.range R).map (fun r => .const r 0)
  have hlen : code.length = R := by simp [code]
  refine ⟨code, hlen, ?_⟩
  intro Q M S0 hQ hS0_h hS0_pc hMpos
  have hloop : ∀ j ≤ R,
      let Sj := (step Q M)^[j] S0
      Sj.halted = false ∧ Sj.pc = pc0 + j ∧
      (∀ r < j, Sj.reg r = 0) ∧ Sj.mem = S0.mem ∧
      (∀ r ≥ j, Sj.reg r = S0.reg r) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨hS0_h, by simpa using hS0_pc, fun _ h => by omega, rfl, fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨h_h, h_pc, h_lt, h_mem, h_ge⟩ := ih (by omega)
      have hqj : Q[pc0 + j]? = some (.const j 0) := by
        have := hQ j (by omega)
        simpa [code, List.getElem?_map, List.getElem?_range (show j < R by omega)] using this
      dsimp only
      rw [Function.iterate_succ_apply']
      simp only [step, writeReg, h_h, h_pc, hqj, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
      refine ⟨trivial, by omega, fun r hr => ?_, h_mem, fun r hr => ?_⟩
      · by_cases hrj : r = j
        · subst hrj; simp
        · rw [Function.update_of_ne hrj]; exact h_lt r (by omega)
      · have hrj : r ≠ j := by omega
        rw [Function.update_of_ne hrj]; exact h_ge r (by omega)
  exact hloop R le_rfl

lemma exec_addBase (rBase pc0 : ℕ) :
    ∃ code : List Instr, code.length = 1 ∧
      ∀ (Q : List Instr) (M : ℕ) (S0 : Config),
        Q[pc0]? = code[0]? →
        S0.halted = false →
        S0.pc = pc0 →
        S0.reg rBase + S0.reg 0 < M →
        let S1 := step Q M S0
        S1.halted = false ∧ S1.pc = pc0 + 1 ∧
          S1.reg rBase = S0.reg rBase + S0.reg 0 ∧ S1.mem = S0.mem ∧
          (∀ r, r ≠ rBase → S1.reg r = S0.reg r) := by
  refine ⟨[.calc .add rBase rBase 0], rfl, ?_⟩
  intro Q M S0 hQ hS0_h hS0_pc hlt
  have hq0 : Q[pc0]? = some (.calc .add rBase rBase 0) := hQ
  simp only [step, writeReg, wordOp, hS0_h, hS0_pc, hq0, Bool.false_eq_true, ↓reduceIte,
    Function.update_self, Nat.mod_eq_of_lt hlt]
  exact ⟨trivial, trivial, trivial, trivial, fun r hr => Function.update_of_ne hr _ _⟩

/-! ### Part 5: Memory bounds, convexity, and final reduction -/

lemma sum_four_pow_100 (a b c d : ℕ) :
    (a + b + c + d) ^ 100 ≤ 4 ^ 100 * (a ^ 100 + b ^ 100 + c ^ 100 + d ^ 100) := by
  set m := max (max a b) (max c d)
  have hle : a + b + c + d ≤ 4 * m := by
    have ha : a ≤ m := le_trans (le_max_left a b) (le_max_left _ _)
    have hb : b ≤ m := le_trans (le_max_right a b) (le_max_left _ _)
    have hc : c ≤ m := le_trans (le_max_left c d) (le_max_right _ _)
    have hd : d ≤ m := le_trans (le_max_right c d) (le_max_right _ _)
    omega
  have hm_le : m ^ 100 ≤ a ^ 100 + b ^ 100 + c ^ 100 + d ^ 100 := by
    have hcases : m = a ∨ m = b ∨ m = c ∨ m = d := by
      rcases max_choice (max a b) (max c d) with h1 | h1
      · rcases max_choice a b with h2 | h2
        · left; omega
        · right; left; omega
      · rcases max_choice c d with h2 | h2
        · right; right; left; omega
        · right; right; right; omega
    rcases hcases with h | h | h | h
    · rw [h]; exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · rw [h]; exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · rw [h]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    · rw [h]; exact Nat.le_add_left _ _
  calc
    (a + b + c + d) ^ 100 ≤ (4 * m) ^ 100 := Nat.pow_le_pow_left hle 100
    _ = 4 ^ 100 * m ^ 100 := mul_pow 4 m 100
    _ ≤ 4 ^ 100 * (a ^ 100 + b ^ 100 + c ^ 100 + d ^ 100) := Nat.mul_le_mul_left _ hm_le

lemma four_term_mul_bound (cK c5 A1 A2 X Y : ℕ) :
    cK * X + c5 * (A1 * X) + c5 * (A2 * X) + c5 * Y ≤
      (cK + c5 * A1 + c5 * A2 + c5) * (X + Y) := by
  have h1 :
      cK * X + c5 * (A1 * X) + c5 * (A2 * X) + c5 * Y =
      (cK + c5 * A1 + c5 * A2) * X + c5 * Y := by ring
  rw [h1, mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right X (Nat.le_add_right _ _))
    (Nat.mul_le_mul_right Y (Nat.le_add_left _ _))

lemma time_bound_combine {Kconst A1 A2 n u1 u2 t δ_boot δ1 δ2 δ3 u_tot : ℕ}
    (hK11 : 11 ≤ Kconst)
    (hu_eq : u_tot ≤ δ_boot + (Kconst - 11) + δ1 + δ2 + δ3)
    (hboot : δ_boot ≤ 3 * (n + 2) + 11)
    (h1 : δ1 ≤ 5 * u1) (h2 : δ2 ≤ 5 * u2) (h3 : δ3 ≤ 5 * t)
    (hu1 : u1 ^ 100 ≤ A1 * (n + 2) ^ 299)
    (hu2 : u2 ^ 100 ≤ A2 * (n + 2) ^ 299) :
    u_tot ^ 100 ≤
      (4 ^ 100 * ((3 + Kconst) ^ 100 + 5 ^ 100 * A1 + 5 ^ 100 * A2 + 5 ^ 100)) *
        ((n + 2) ^ 299 + t ^ 100) := by
  have hKmul : Kconst ≤ Kconst * (n + 2) := Nat.le_mul_of_pos_right Kconst (Nat.succ_pos _)
  have hu_le : u_tot ≤ (3 + Kconst) * (n + 2) + 5 * u1 + 5 * u2 + 5 * t := by
    clear hu1 hu2
    rw [Nat.add_mul]
    omega
  have hpow_n : (n + 2) ^ 100 ≤ (n + 2) ^ 299 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hsum4 :
      (3 + Kconst) ^ 100 * (n + 2) ^ 100 + 5 ^ 100 * u1 ^ 100 +
        5 ^ 100 * u2 ^ 100 + 5 ^ 100 * t ^ 100 ≤
      (3 + Kconst) ^ 100 * (n + 2) ^ 299 + 5 ^ 100 * (A1 * (n + 2) ^ 299) +
        5 ^ 100 * (A2 * (n + 2) ^ 299) + 5 ^ 100 * t ^ 100 :=
    Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.mul_le_mul_left _ hpow_n)
          (Nat.mul_le_mul_left _ hu1))
        (Nat.mul_le_mul_left _ hu2))
      _
  calc
    u_tot ^ 100 ≤ ((3 + Kconst) * (n + 2) + 5 * u1 + 5 * u2 + 5 * t) ^ 100 :=
      Nat.pow_le_pow_left hu_le 100
    _ ≤ 4 ^ 100 * (((3 + Kconst) * (n + 2)) ^ 100 + (5 * u1) ^ 100 + (5 * u2) ^ 100 + (5 * t) ^ 100) :=
      sum_four_pow_100 _ _ _ _
    _ = 4 ^ 100 * ((3 + Kconst) ^ 100 * (n + 2) ^ 100 + 5 ^ 100 * u1 ^ 100 +
        5 ^ 100 * u2 ^ 100 + 5 ^ 100 * t ^ 100) := by
      simp only [mul_pow]
    _ ≤ 4 ^ 100 * ((3 + Kconst) ^ 100 * (n + 2) ^ 299 + 5 ^ 100 * (A1 * (n + 2) ^ 299) +
        5 ^ 100 * (A2 * (n + 2) ^ 299) + 5 ^ 100 * t ^ 100) :=
      Nat.mul_le_mul_left _ hsum4
    _ ≤ (4 ^ 100 * ((3 + Kconst) ^ 100 + 5 ^ 100 * A1 + 5 ^ 100 * A2 + 5 ^ 100)) *
        ((n + 2) ^ 299 + t ^ 100) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (four_term_mul_bound ((3 + Kconst) ^ 100) (5 ^ 100) A1 A2 ((n + 2) ^ 299) (t ^ 100))

lemma base_pow_ge_four (n : ℕ) : 4 ≤ 2 ^ ((n + 2).log2 + 1) := by
  have hlog : 1 ≤ (n + 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have : 2 ^ 2 ≤ 2 ^ ((n + 2).log2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma n_add_two_lt_base (n : ℕ) : n + 2 < 2 ^ ((n + 2).log2 + 1) :=
  Nat.lt_log2_self

lemma n_pow_lt_base_pow_succ (C n : ℕ) :
    n ^ C < (2 ^ ((n + 2).log2 + 1)) ^ (C + 1) := by
  set P := 2 ^ ((n + 2).log2 + 1)
  have hP4 : 4 ≤ P := base_pow_ge_four n
  have hltP : n + 2 < P := n_add_two_lt_base n
  have h1 : n ^ C ≤ P ^ C := Nat.pow_le_pow_left (by omega) C
  have h2 : P ^ C < P ^ (C + 1) := by
    rw [pow_succ]
    have hpos : 0 < P ^ C := Nat.pos_of_ne_zero (pow_ne_zero C (by omega))
    nlinarith
  exact lt_of_le_of_lt h1 h2

lemma inputMemory_lt_pow {C n d : ℕ} {w : Fin n → Fin n → ℕ}
    (hw : ValidInput C w) (hd : C + 4 ≤ d) (a : ℕ) :
    inputMemory n w a < 2 ^ (d * ((n + 2).log2 + 1)) := by
  set P := 2 ^ ((n + 2).log2 + 1)
  have hP4 : 4 ≤ P := base_pow_ge_four n
  have hltP : n + 2 < P := n_add_two_lt_base n
  have hMd : 2 ^ (d * ((n + 2).log2 + 1)) = P ^ d := by
    rw [mul_comm, pow_mul]
  rw [hMd]
  cases a with
  | zero =>
    simp only [inputMemory]
    calc
      n < P := by omega
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  | succ k =>
    simp only [inputMemory]
    split_ifs with h1 h2
    · calc
        w ⟨k / n, h1⟩ ⟨k % n, h2⟩ ≤ n ^ C := hw.2.2 _ _
        _ < P ^ (C + 1) := n_pow_lt_base_pow_succ C n
        _ ≤ P ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.pos_of_ne_zero (pow_ne_zero d (by omega))
    · exact Nat.pos_of_ne_zero (pow_ne_zero d (by omega))

lemma getD_lt_of_forall_mem_lt {l : List ℕ} {K : ℕ} (hK : 0 < K)
    (hmem : ∀ x ∈ l, x < K) (a : ℕ) : l.getD a 0 < K := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[a]? with
  | none => exact hK
  | some x =>
    simp only [Option.getD_some]
    exact hmem x (List.mem_of_getElem? h)

lemma enc_getD_lt_pow {C n d : ℕ} {F : Fin n → Fin n → Option (List ℕ)}
    (hF : ∀ i j L, F i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C)
    (hd : C + 4 ≤ d) (a : ℕ) :
    (n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
      match F i j with | none => [0] | some L => (L.length + 1) :: L))).getD a 0 <
    2 ^ (d * ((n + 2).log2 + 1)) := by
  set P := 2 ^ ((n + 2).log2 + 1)
  have hP4 : 4 ≤ P := base_pow_ge_four n
  have hltP : n + 2 < P := n_add_two_lt_base n
  have hMd : 2 ^ (d * ((n + 2).log2 + 1)) = P ^ d := by rw [mul_comm, pow_mul]
  rw [hMd]
  apply getD_lt_of_forall_mem_lt (Nat.pos_of_ne_zero (pow_ne_zero d (by omega)))
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx1
  · calc
      x < P := by omega
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  · rw [List.mem_flatMap] at hx1
    obtain ⟨i, _, hx2⟩ := hx1
    rw [List.mem_flatMap] at hx2
    obtain ⟨j, _, hx3⟩ := hx2
    cases hFij : F i j with
    | none =>
      rw [hFij] at hx3
      simp only [List.mem_singleton] at hx3
      subst hx3
      exact Nat.pos_of_ne_zero (pow_ne_zero d (by omega))
    | some L =>
      rw [hFij] at hx3
      obtain ⟨hLnd, hL2, hLprod⟩ := hF i j L hFij
      rcases List.mem_cons.mp hx3 with rfl | hg
      · have hlen_le : L.length + 1 ≤ n ^ C := by
          have h1 : L.length < 2 ^ L.length := Nat.lt_two_pow_self
          have h2 : 2 ^ L.length ≤ (L.length + 1).factorial := two_pow_le_factorial L.length
          have h3 : (L.length + 1).factorial ≤ L.prod := factorial_le_list_prod L hLnd hL2
          omega
        calc
          L.length + 1 ≤ n ^ C := hlen_le
          _ < P ^ (C + 1) := n_pow_lt_base_pow_succ C n
          _ ≤ P ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      · have hprod_pos : 0 < L.prod := by
          apply List.prod_pos
          intro y hy
          have := hL2 y hy
          omega
        have hg_le : x ≤ L.prod := Nat.le_of_dvd hprod_pos (List.dvd_prod hg)
        calc
          x ≤ L.prod := hg_le
          _ ≤ n ^ C := hLprod
          _ < P ^ (C + 1) := n_pow_lt_base_pow_succ C n
          _ ≤ P ^ d := Nat.pow_le_pow_right (by omega) (by omega)

lemma data_getD_lt_pow {C n : ℕ} {E : List (ℕ × ℕ)}
    (hE_bd : ∀ e ∈ E, e.1 < e.2 ∧ e.2 ≤ 4 * E.length + 1)
    (hE_poly : E.length ≤ n ^ (2 * C + 2)) (a : ℕ) :
    (n :: E.length :: E.flatMap (fun e => [e.1, e.2])).getD a 0 <
    (2 ^ ((n + 2).log2 + 1)) ^ (2 * C + 4) := by
  set P := 2 ^ ((n + 2).log2 + 1)
  have hP4 : 4 ≤ P := base_pow_ge_four n
  have hltP : n + 2 < P := n_add_two_lt_base n
  have h4E : 4 * E.length + 1 < P ^ (2 * C + 4) := by
    have h1 : E.length ≤ P ^ (2 * C + 2) :=
      le_trans hE_poly (Nat.pow_le_pow_left (by omega) (2 * C + 2))
    have hPpos : 1 ≤ P ^ (2 * C + 2) := Nat.one_le_pow _ _ (by omega)
    have hPsq : 16 ≤ P ^ 2 := by nlinarith
    have hpow : P ^ (2 * C + 4) = P ^ 2 * P ^ (2 * C + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    nlinarith
  apply getD_lt_of_forall_mem_lt (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx1
  · calc
      x < P := by omega
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ (2 * C + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · omega
    · rw [List.mem_flatMap] at hx2
      obtain ⟨e, he, hxe⟩ := hx2
      have hbd := hE_bd e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
      rcases hxe with rfl | rfl <;> omega

lemma three_mul_pow_lt_pow_add_three (P D0 d : ℕ) (hP : 4 ≤ P) (hd : D0 + 3 ≤ d) :
    3 * P ^ D0 < P ^ d := by
  have hPpos : 1 ≤ P := by omega
  have hpos : 0 < P ^ D0 := Nat.pos_of_ne_zero (pow_ne_zero D0 (by omega))
  have h64 : 4 ≤ P ^ 3 := by
    have : 4 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hP 3
    omega
  calc
    3 * P ^ D0 < 4 * P ^ D0 := by omega
    _ ≤ P ^ 3 * P ^ D0 := Nat.mul_le_mul_right _ h64
    _ = P ^ (D0 + 3) := by rw [← pow_add, add_comm]
    _ ≤ P ^ d := Nat.pow_le_pow_right hPpos hd

lemma reg_lt_of_le_max {p : List Instr} {R R' : ℕ} (hRR' : R ≤ R')
    (hp : ∀ i ∈ p,
      match i with
      | .const dst _ => dst < R
      | .calc _ dst l r => dst < R ∧ l < R ∧ r < R
      | .load dst addr => dst < R ∧ addr < R
      | .store addr src => addr < R ∧ src < R
      | .jump _ => True
      | .jumpLT l r _ => l < R ∧ r < R
      | .halt => True) :
    ∀ i ∈ p,
      match i with
      | .const dst _ => dst < R'
      | .calc _ dst l r => dst < R' ∧ l < R' ∧ r < R'
      | .load dst addr => dst < R' ∧ addr < R'
      | .store addr src => addr < R' ∧ src < R'
      | .jump _ => True
      | .jumpLT l r _ => l < R' ∧ r < R'
      | .halt => True := by
  intro i hi
  have h := hp i hi
  cases i <;> dsimp only at h ⊢ <;> omega

lemma getElem?_prefix_step {α : Type*} {L A B : List α}
    (hL : ∀ j < (A ++ B).length, L[j]? = (A ++ B)[j]?) :
    (∀ j < A.length, L[j]? = A[j]?) ∧
    (∀ j < B.length, L[A.length + j]? = B[j]?) := by
  constructor
  · intro j hj
    have h1 := hL j (by rw [List.length_append]; omega)
    rw [List.getElem?_append_left hj] at h1
    exact h1
  · intro j hj
    have h1 := hL (A.length + j) (by rw [List.length_append]; omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h1
    exact h1

lemma two_lt_three_mul {a b c M : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hc : 3 * c < M) :
    a + b < M := by omega

lemma three_lt_three_mul {a b c d M : ℕ} (ha : a < d) (hb : b < d) (hc : c ≤ d) (hd : 3 * d < M) :
    a + b + c < M := by omega

lemma one_lt_three_mul {a c M : ℕ} (ha : a ≤ c) (hc : 3 * c < M) :
    a < M := by omega

lemma u_tot_le_kconst (δ_boot d1 d2 b R δ1 δ2 δ3 : ℕ) :
    let Kconst := 11 + (d1 + 1) + R + 1 + (d2 + 1) + R + 1 + (b + 1) + R + 1
    11 ≤ Kconst ∧
      δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1) + R + δ3 + 1 ≤
        δ_boot + (Kconst - 11) + δ1 + δ2 + δ3 := by
  dsimp only
  omega

theorem main : H1 → H2 → OMA.R_mo_104415_R1.H2 := by
  intro h1 h2 C
  obtain ⟨fac, q1, d1, A1, hd1, hq1⟩ := h1 C
  obtain ⟨lift, q2, d2, A2, hd2, hq2⟩ := h2 C
  let F_of : (n : ℕ) → (Fin n → Fin n → ℕ) → Fin n → Fin n → Option (List ℕ) :=
    fun n w i j => if w i j = 0 then none else some (fac n w i j)
  let build : (n : ℕ) → (Fin n → Fin n → ℕ) → List (ℕ × ℕ) :=
    fun n w => lift n (F_of n w)
  have hF_valid : ∀ (n : ℕ) (w : Fin n → Fin n → ℕ), ValidInput C w →
      (∀ i, F_of n w i i = none) ∧ (∀ i j, F_of n w i j = F_of n w j i) ∧
      (∀ i j L, F_of n w i j = some L → L.Nodup ∧ (∀ g ∈ L, 2 ≤ g) ∧ L.prod ≤ n ^ C) := by
    intro n w hw
    obtain ⟨hsym_f, _, hnd_f, hge2_f, _, hdvd_f, _, _⟩ := hq1 n w hw
    refine ⟨fun i => by simp [F_of, hw.1 i], fun i j => by simp [F_of, hw.2.1 i j, hsym_f i j], ?_⟩
    intro i j L hL
    dsimp only [F_of] at hL
    by_cases h0 : w i j = 0
    · simp [h0] at hL
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hL
      subst hL
      have hpos : 0 < w i j := Nat.pos_of_ne_zero h0
      exact ⟨hnd_f i j, hge2_f i j, le_trans (Nat.le_of_dvd hpos (hdvd_f i j hpos)) (hw.2.2 i j)⟩
  have henc_eq : ∀ (n : ℕ) (w : Fin n → Fin n → ℕ),
      (n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
        if w i j = 0 then [0] else ((fac n w i j).length + 1) :: fac n w i j))) =
      (n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
        match F_of n w i j with | none => [0] | some L => (L.length + 1) :: L))) := by
    intro n w
    congr 1
    apply List.flatMap_congr
    intro i _
    apply List.flatMap_congr
    intro j _
    dsimp only [F_of]
    split_ifs <;> rfl
  refine ⟨4 ^ (100 * (2 * 2 ^ (400 * C + 1))), build, ?_, ?_⟩
  · -- Part A: Combinatorial guarantees on `build n w`
    intro n w hw
    obtain ⟨hsym_f, _, _, hge2_f, hcop_f, hdvd_f, hprime_f, _⟩ := hq1 n w hw
    have hFv := hF_valid n w hw
    obtain ⟨⟨hnd, hlt, V, lbl, hV, hinj, hpar_bd, hEiff⟩, _⟩ := hq2 n (F_of n w) hFv
    have hV_le : V.card ≤ 2 * (build n w).length :=
      card_V_le_two_mul_E hFv.1 hFv.2.1 hV hinj hEiff
    have he_bd : ∀ e ∈ build n w, e.1 < e.2 ∧ e.2 ≤ 4 * (build n w).length + 1 := by
      intro ⟨u, v⟩ huv
      have h1 : u < v := hlt (u, v) huv
      obtain ⟨_, i, j, L, A, B', hFij, _, hB', _, rfl⟩ := (hEiff u v).mp huv
      have hvV : (j, B') ∈ V := (hV j B').mpr ⟨i, L, by rwa [hFv.2.1], hB'⟩
      have hlv : lbl (j, B') < 2 * V.card := (hpar_bd (j, B') hvV).2
      exact ⟨h1, by omega⟩
    have hlen_bds := E_length_bounds hnd hFv.2.2 hEiff
    have htri := signed_triangle_sum_eq hw.1 hw.2.1 hsym_f hge2_f hcop_f hdvd_f hprime_f
      hnd hV hinj (fun v hv => (hpar_bd v hv).1) hEiff
    exact ⟨⟨hnd, he_bd, hlen_bds.1⟩, htri⟩
  · -- Part B: Universal 3-stage Word-RAM compilation and simulation
    intro p b
    obtain ⟨R1, hR1_pos, hq1_regs⟩ := exists_max_reg q1
    obtain ⟨R2, hR2_pos, hq2_regs⟩ := exists_max_reg q2
    obtain ⟨Rp, hRp_pos, hp_regs⟩ := exists_max_reg p
    let R := max R1 (max R2 Rp)
    have hR_pos : 0 < R := lt_of_lt_of_le hR1_pos (le_max_left _ _)
    have hq1_R := reg_lt_of_le_max (le_max_left R1 (max R2 Rp)) hq1_regs
    have hq2_R := reg_lt_of_le_max (le_trans (le_max_left R2 Rp) (le_max_right R1 _)) hq2_regs
    have hp_R := reg_lt_of_le_max (le_trans (le_max_right R2 Rp) (le_max_right R1 _)) hp_regs
    let rMin := R
    let rBase := R + 1
    let rTmp := R + 2
    let rP := R + 3
    let rN3 := R + 4
    let rTwo := R + 5
    -- Build the 13 consecutive code blocks and their prefix lists
    obtain ⟨c_boot, hlen_boot, hspec_boot⟩ :=
      exec_boot rP rN3 rTwo rTmp (by omega) (by omega) (by omega) (by omega)
    let L0 := c_boot
    have hL0 : L0.length = 10 := hlen_boot
    obtain ⟨c_pow1, hlen_pow1, hspec_pow1⟩ := exec_setPow rMin rP L0.length d1 (by omega)
    let L1 := L0 ++ c_pow1
    have hL1 : L1.length = L0.length + (d1 + 1) := by rw [List.length_append, hlen_pow1]
    obtain ⟨c_clr1, hlen_clr1, hspec_clr1⟩ := exec_clearRegs R L1.length
    let L2 := L1 ++ c_clr1
    have hL2 : L2.length = L1.length + R := by rw [List.length_append, hlen_clr1]
    obtain ⟨c_sim1, hlen_sim1, hspec_sim1⟩ :=
      exists_sim_module q1 R rMin rBase rTmp L2.length (L2.length + q1.length * 10) hq1_R
        (by omega) (by omega) (by omega) (by omega) (by omega)
    let L3 := L2 ++ c_sim1
    have hL3 : L3.length = L2.length + q1.length * 10 := by rw [List.length_append, hlen_sim1]
    obtain ⟨c_add1, hlen_add1, hspec_add1⟩ := exec_addBase rBase L3.length
    let L4 := L3 ++ c_add1
    have hL4 : L4.length = L3.length + 1 := by rw [List.length_append, hlen_add1]
    obtain ⟨c_pow2, hlen_pow2, hspec_pow2⟩ := exec_setPow rMin rP L4.length d2 (by omega)
    let L5 := L4 ++ c_pow2
    have hL5 : L5.length = L4.length + (d2 + 1) := by rw [List.length_append, hlen_pow2]
    obtain ⟨c_clr2, hlen_clr2, hspec_clr2⟩ := exec_clearRegs R L5.length
    let L6 := L5 ++ c_clr2
    have hL6 : L6.length = L5.length + R := by rw [List.length_append, hlen_clr2]
    obtain ⟨c_sim2, hlen_sim2, hspec_sim2⟩ :=
      exists_sim_module q2 R rMin rBase rTmp L6.length (L6.length + q2.length * 10) hq2_R
        (by omega) (by omega) (by omega) (by omega) (by omega)
    let L7 := L6 ++ c_sim2
    have hL7 : L7.length = L6.length + q2.length * 10 := by rw [List.length_append, hlen_sim2]
    obtain ⟨c_add2, hlen_add2, hspec_add2⟩ := exec_addBase rBase L7.length
    let L8 := L7 ++ c_add2
    have hL8 : L8.length = L7.length + 1 := by rw [List.length_append, hlen_add2]
    obtain ⟨c_pow3, hlen_pow3, hspec_pow3⟩ := exec_setPow rMin rP L8.length b (by omega)
    let L9 := L8 ++ c_pow3
    have hL9 : L9.length = L8.length + (b + 1) := by rw [List.length_append, hlen_pow3]
    obtain ⟨c_clr3, hlen_clr3, hspec_clr3⟩ := exec_clearRegs R L9.length
    let L10 := L9 ++ c_clr3
    have hL10 : L10.length = L9.length + R := by rw [List.length_append, hlen_clr3]
    obtain ⟨c_sim3, hlen_sim3, hspec_sim3⟩ :=
      exists_sim_module p R rMin rBase rTmp L10.length (L10.length + p.length * 10) hp_R
        (by omega) (by omega) (by omega) (by omega) (by omega)
    let L11 := L10 ++ c_sim3
    have hL11 : L11.length = L10.length + p.length * 10 := by rw [List.length_append, hlen_sim3]
    let Q : List Instr := L11 ++ [Instr.halt]
    let d := max (C + 4) (max (max d1 d2) (max b (2 * C + 4)) + 3)
    let Kconst := 11 + (d1 + 1) + R + 1 + (d2 + 1) + R + 1 + (b + 1) + R + 1
    refine ⟨Q, d, 4 ^ 100 * ((3 + Kconst) ^ 100 + 5 ^ 100 * A1 + 5 ^ 100 * A2 + 5 ^ 100),
      le_max_left _ _, ?_⟩
    -- Peel all 13 slices in O(1) each via `getElem?_prefix_step`
    have hP12 : ∀ j < Q.length, Q[j]? = Q[j]? := fun _ _ => rfl
    obtain ⟨hP11, hQ_halt_s⟩ := getElem?_prefix_step hP12
    obtain ⟨hP10, hQ_sim3⟩ := getElem?_prefix_step hP11
    obtain ⟨hP9, hQ_clr3⟩ := getElem?_prefix_step hP10
    obtain ⟨hP8, hQ_pow3⟩ := getElem?_prefix_step hP9
    obtain ⟨hP7, hQ_add2_s⟩ := getElem?_prefix_step hP8
    obtain ⟨hP6, hQ_sim2⟩ := getElem?_prefix_step hP7
    obtain ⟨hP5, hQ_clr2⟩ := getElem?_prefix_step hP6
    obtain ⟨hP4, hQ_pow2⟩ := getElem?_prefix_step hP5
    obtain ⟨hP3, hQ_add1_s⟩ := getElem?_prefix_step hP4
    obtain ⟨hP2, hQ_sim1⟩ := getElem?_prefix_step hP3
    obtain ⟨hP1, hQ_clr1⟩ := getElem?_prefix_step hP2
    obtain ⟨hQ_boot, hQ_pow1⟩ := getElem?_prefix_step hP1
    have hQ_add1 : Q[L3.length]? = c_add1[0]? := by
      simpa using hQ_add1_s 0 (by rw [hlen_add1]; exact Nat.zero_lt_one)
    have hQ_add2 : Q[L7.length]? = c_add2[0]? := by
      simpa using hQ_add2_s 0 (by rw [hlen_add2]; exact Nat.zero_lt_one)
    have hQ_halt : Q[L11.length]? = some .halt := by
      simpa using hQ_halt_s 0 (by simp)
    -- Small index distinctness facts proved once
    have hMin_ge : R ≤ rMin := le_rfl
    have hBase_ge : R ≤ rBase := Nat.le_succ R
    have hP_ge : R ≤ rP := Nat.le_add_right R 3
    have hBase_ne_Min : rBase ≠ rMin := Nat.succ_ne_self R
    have hP_ne_Min : rP ≠ rMin := by dsimp only [rP, rMin]; omega
    have hBase_ne_Tmp : rBase ≠ rTmp := by dsimp only [rBase, rTmp]; omega
    have hP_ne_Tmp : rP ≠ rTmp := by dsimp only [rP, rTmp]; omega
    have hP_ne_Base : rP ≠ rBase := by dsimp only [rP, rBase]; omega
    have hBase_ne_P : rBase ≠ rP := hP_ne_Base.symm
    have hBase_ne_N3 : rBase ≠ rN3 := by dsimp only [rBase, rN3]; omega
    have hBase_ne_Two : rBase ≠ rTwo := by dsimp only [rBase, rTwo]; omega
    -- Execute for every valid input (n, w) and halting time t of p
    intro n w hw t
    dsimp only
    intro hout_halted
    set P := 2 ^ ((n + 2).log2 + 1)
    set M_d := 2 ^ (d * ((n + 2).log2 + 1))
    set M1 := 2 ^ (d1 * ((n + 2).log2 + 1))
    set M2 := 2 ^ (d2 * ((n + 2).log2 + 1))
    set Mb := 2 ^ (b * ((n + 2).log2 + 1))
    have hP4 : 4 ≤ P := base_pow_ge_four n
    have hPpos : 1 ≤ P := le_trans (by decide) hP4
    have hltP : n + 2 < P := n_add_two_lt_base n
    have hMd_eq : M_d = P ^ d := by simp only [M_d, P]; rw [mul_comm, pow_mul]
    have hM1_eq : M1 = P ^ d1 := by simp only [M1, P]; rw [mul_comm, pow_mul]
    have hM2_eq : M2 = P ^ d2 := by simp only [M2, P]; rw [mul_comm, pow_mul]
    have hMb_eq : Mb = P ^ b := by simp only [Mb, P]; rw [mul_comm, pow_mul]
    have hPne0 : P ≠ 0 := Nat.ne_of_gt hPpos
    have hM1_pos : 0 < M1 := by rw [hM1_eq]; exact Nat.pos_of_ne_zero (pow_ne_zero _ hPne0)
    have hM2_pos : 0 < M2 := by rw [hM2_eq]; exact Nat.pos_of_ne_zero (pow_ne_zero _ hPne0)
    have hMb_pos : 0 < Mb := by rw [hMb_eq]; exact Nat.pos_of_ne_zero (pow_ne_zero _ hPne0)
    have hMd_pos : 0 < M_d := by rw [hMd_eq]; exact Nat.pos_of_ne_zero (pow_ne_zero _ hPne0)
    set D0 := max (max d1 d2) (max b (2 * C + 4))
    have hd_ge : D0 + 3 ≤ d := le_max_right _ _
    have hd1_le_D0 : d1 ≤ D0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hd2_le_D0 : d2 ≤ D0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hb_le_D0 : b ≤ D0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hPD0_3 : 3 * P ^ D0 < M_d := by
      rw [hMd_eq]
      exact three_mul_pow_lt_pow_add_three P D0 d hP4 hd_ge
    have hM1_le_D0 : M1 ≤ P ^ D0 := by rw [hM1_eq]; exact Nat.pow_le_pow_right hPpos hd1_le_D0
    have hM2_le_D0 : M2 ≤ P ^ D0 := by rw [hM2_eq]; exact Nat.pow_le_pow_right hPpos hd2_le_D0
    have hMb_le_D0 : Mb ≤ P ^ D0 := by rw [hMb_eq]; exact Nat.pow_le_pow_right hPpos hb_le_D0
    have hK3_le_D0 : P ^ (max b (2 * C + 4)) ≤ P ^ D0 :=
      Nat.pow_le_pow_right hPpos (le_max_right _ _)
    have hdvd1 : M1 ∣ M_d := by
      rw [hM1_eq, hMd_eq]; exact pow_dvd_pow P (le_trans hd1_le_D0 (le_trans (Nat.le_add_right D0 3) hd_ge))
    have hdvd2 : M2 ∣ M_d := by
      rw [hM2_eq, hMd_eq]; exact pow_dvd_pow P (le_trans hd2_le_D0 (le_trans (Nat.le_add_right D0 3) hd_ge))
    have hdvdb : Mb ∣ M_d := by
      rw [hMb_eq, hMd_eq]; exact pow_dvd_pow P (le_trans hb_le_D0 (le_trans (Nat.le_add_right D0 3) hd_ge))
    -- Obtain H1 and H2 execution facts
    obtain ⟨_, _, _, _, _, _, _, u1, hu1_bd, hu1_halt, hu1_mem⟩ := hq1 n w hw
    have hFv := hF_valid n w hw
    obtain ⟨⟨hEnd, hElt, V, lbl, hV, hinj, hpar_bd, hEiff⟩, u2, hu2_bd, hu2_halt, hu2_mem⟩ :=
      hq2 n (F_of n w) hFv
    have hV_le : V.card ≤ 2 * (build n w).length :=
      card_V_le_two_mul_E hFv.1 hFv.2.1 hV hinj hEiff
    have he_bd : ∀ e ∈ build n w, e.1 < e.2 ∧ e.2 ≤ 4 * (build n w).length + 1 := by
      intro ⟨u, v⟩ huv
      have h1 : u < v := hElt (u, v) huv
      obtain ⟨_, i, j, L, A, B', hFij, _, hB', _, rfl⟩ := (hEiff u v).mp huv
      have hvV : (j, B') ∈ V := (hV j B').mpr ⟨i, L, by rwa [hFv.2.1], hB'⟩
      have hlv : lbl (j, B') < 2 * V.card := (hpar_bd (j, B') hvV).2
      exact ⟨h1, by omega⟩
    have hE_poly : (build n w).length ≤ n ^ (2 * C + 2) := (E_length_bounds hEnd hFv.2.2 hEiff).2
    -- Start config of outer machine Q
    let S0 : Config := ⟨0, fun _ => 0, inputMemory n w, false⟩
    have hP_le_D0 : P ≤ P ^ D0 := by
      have h1D0 : 1 ≤ D0 := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_trans (Nat.le_add_left 4 C) (le_trans hd1 hd1_le_D0))
      simpa using Nat.pow_le_pow_right hPpos h1D0
    have hP_lt_Md : P < M_d := one_lt_three_mul hP_le_D0 hPD0_3
    have hn3_lt_Md : n + 3 < M_d := lt_of_le_of_lt hltP hP_lt_Md
    -- Step 0: Boot
    obtain ⟨δ_boot, hδ_boot_le, hB_h, hB_pc, hB_P, hB_mem, hB_oth⟩ :=
      hspec_boot Q M_d n S0 (fun j hj => hQ_boot j (hL0.symm ▸ hj)) rfl rfl rfl hP_lt_Md hn3_lt_Md
    set S_b := (step Q M_d)^[δ_boot] S0
    have hB_base : S_b.reg rBase = 0 := hB_oth rBase hBase_ne_P hBase_ne_N3 hBase_ne_Two hBase_ne_Tmp
    -- Step 1a: rMin := P ^ d1 = M1
    have hP1 := hspec_pow1 Q M_d P S_b (fun j hj => hQ_pow1 j (hlen_pow1.symm ▸ hj))
      hB_h (hB_pc.trans hL0.symm) hB_P hPpos (hM1_eq ▸ one_lt_three_mul hM1_le_D0 hPD0_3)
    set S_1p := (step Q M_d)^[d1 + 1] S_b
    -- Step 1b: Clear regs 0 .. R - 1
    have hC1 := hspec_clr1 Q M_d S_1p (fun j hj => hQ_clr1 j (hlen_clr1.symm ▸ hj))
      hP1.1 (hP1.2.1.trans hL1.symm) hMd_pos
    set S_1c := (step Q M_d)^[R] S_1p
    -- Step 1c: Simulate q1 at offset BASE = 0
    let s1_0 : Config := ⟨0, fun _ => 0, inputMemory n w, false⟩
    have hs1_mem_bd : ∀ a, s1_0.mem a < M1 := inputMemory_lt_pow hw hd1
    have hS1c_min : S_1c.reg rMin = M1 := by rw [hC1.2.2.2.2 rMin hMin_ge, hP1.2.2.1, hM1_eq]
    have hS1c_base : S_1c.reg rBase = 0 := by
      rw [hC1.2.2.2.2 rBase hBase_ge, hP1.2.2.2.2 rBase hBase_ne_Min, hB_base]
    have hS1c_P : S_1c.reg rP = P := by
      rw [hC1.2.2.2.2 rP hP_ge, hP1.2.2.2.2 rP hP_ne_Min, hB_P]
    obtain ⟨δ1, hδ1_le, hS1_h, hS1_pc, hS1_reg, hS1_mem, hS1_hi⟩ :=
      hspec_sim1 Q M1 M_d 0 M1 hQ_sim1 hM1_pos hdvd1 le_rfl
        (by rw [zero_add]; exact one_lt_three_mul hM1_le_D0 hPD0_3)
        (two_lt_three_mul hM1_le_D0 hM1_le_D0 hPD0_3)
        s1_0 u1 S_1c rfl (fun _ => hM1_pos) hs1_mem_bd hu1_halt hC1.1
        (by rw [hC1.2.1, ← hL2]; simp [s1_0]) hS1c_min hS1c_base hC1.2.2.1
        (by intro a; rw [hC1.2.2.2.1, hP1.2.2.2.1, hB_mem]; simp [S0, s1_0])
    set S_1 := (step Q M_d)^[δ1] S_1c
    set out1 := run q1 d1 n w u1
    have hout1_eq : (step q1 M1)^[u1] s1_0 = out1 := rfl
    have hbase1_lt : out1.reg 0 < M1 :=
      (reg_mem_bound_of_init (p := q1) hM1_pos le_rfl (fun _ => hM1_pos) hs1_mem_bd u1).1 0
    have hbase1_lt_D0 : out1.reg 0 < P ^ D0 := lt_of_lt_of_le hbase1_lt hM1_le_D0
    have hS1_reg0 : S_1.reg 0 = out1.reg 0 := hS1_reg 0 hR_pos
    have hS1_base : S_1.reg rBase = 0 := by rw [hS1_hi rBase hBase_ge hBase_ne_Tmp, hS1c_base]
    have hS1_P : S_1.reg rP = P := by rw [hS1_hi rP hP_ge hP_ne_Tmp, hS1c_P]
    -- Step 2a: rBase := 0 + out1.reg 0
    have hA1 := hspec_add1 Q M_d S_1 hQ_add1 hS1_h (hS1_pc.trans hL3.symm)
      (by rw [hS1_base, hS1_reg0, zero_add]; exact one_lt_three_mul (le_of_lt hbase1_lt_D0) hPD0_3)
    set S_2a := step Q M_d S_1
    have hS2a_base : S_2a.reg rBase = out1.reg 0 := by rw [hA1.2.2.1, hS1_base, hS1_reg0, zero_add]
    have hS2a_P : S_2a.reg rP = P := by rw [hA1.2.2.2.2 rP hP_ne_Base, hS1_P]
    -- Step 2b: rMin := P ^ d2 = M2
    have hP2 := hspec_pow2 Q M_d P S_2a (fun j hj => hQ_pow2 j (hlen_pow2.symm ▸ hj))
      hA1.1 (hA1.2.1.trans hL4.symm) hS2a_P hPpos (hM2_eq ▸ one_lt_three_mul hM2_le_D0 hPD0_3)
    set S_2p := (step Q M_d)^[d2 + 1] S_2a
    -- Step 2c: Clear regs 0 .. R - 1
    have hC2 := hspec_clr2 Q M_d S_2p (fun j hj => hQ_clr2 j (hlen_clr2.symm ▸ hj))
      hP2.1 (hP2.2.1.trans hL5.symm) hMd_pos
    set S_2c := (step Q M_d)^[R] S_2p
    -- Step 2d: Simulate q2 at offset BASE = out1.reg 0
    let enc2 := n :: (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
      match F_of n w i j with | none => [0] | some L => (L.length + 1) :: L))
    let s2_0 : Config := ⟨0, fun _ => 0, fun a => enc2.getD a 0, false⟩
    have hs2_mem_bd : ∀ a, s2_0.mem a < M2 := enc_getD_lt_pow hFv.2.2 hd2
    have hS2c_min : S_2c.reg rMin = M2 := by rw [hC2.2.2.2.2 rMin hMin_ge, hP2.2.2.1, hM2_eq]
    have hS2c_base : S_2c.reg rBase = out1.reg 0 := by
      rw [hC2.2.2.2.2 rBase hBase_ge, hP2.2.2.2.2 rBase hBase_ne_Min, hS2a_base]
    have hS2c_P : S_2c.reg rP = P := by
      rw [hC2.2.2.2.2 rP hP_ge, hP2.2.2.2.2 rP hP_ne_Min, hS2a_P]
    have hS2c_mem : ∀ a, S_2c.mem (out1.reg 0 + a) = s2_0.mem a := by
      intro a
      rw [hC2.2.2.2.1, hP2.2.2.2.1, hA1.2.2.2.1]
      have hm := hS1_mem (out1.reg 0 + a)
      simp only [zero_add, hout1_eq] at hm
      rw [hm, hu1_mem a, henc_eq n w]
    obtain ⟨δ2, hδ2_le, hS2_h, hS2_pc, hS2_reg, hS2_mem, hS2_hi⟩ :=
      hspec_sim2 Q M2 M_d (out1.reg 0) M2 hQ_sim2 hM2_pos hdvd2 le_rfl
        (two_lt_three_mul (le_of_lt hbase1_lt_D0) hM2_le_D0 hPD0_3)
        (two_lt_three_mul hM2_le_D0 hM2_le_D0 hPD0_3)
        s2_0 u2 S_2c rfl (fun _ => hM2_pos) hs2_mem_bd hu2_halt hC2.1
        (by rw [hC2.2.1, ← hL6]; simp [s2_0]) hS2c_min hS2c_base hC2.2.2.1 hS2c_mem
    set S_2 := (step Q M_d)^[δ2] S_2c
    set out2 := (step q2 M2)^[u2] s2_0
    have hbase2_lt : out2.reg 0 < M2 :=
      (reg_mem_bound_of_init (p := q2) hM2_pos le_rfl (fun _ => hM2_pos) hs2_mem_bd u2).1 0
    have hbase2_lt_D0 : out2.reg 0 < P ^ D0 := lt_of_lt_of_le hbase2_lt hM2_le_D0
    have hS2_reg0 : S_2.reg 0 = out2.reg 0 := hS2_reg 0 hR_pos
    have hS2_base : S_2.reg rBase = out1.reg 0 := by rw [hS2_hi rBase hBase_ge hBase_ne_Tmp, hS2c_base]
    have hS2_P : S_2.reg rP = P := by rw [hS2_hi rP hP_ge hP_ne_Tmp, hS2c_P]
    -- Step 3a: rBase := out1.reg 0 + out2.reg 0
    have hA2 := hspec_add2 Q M_d S_2 hQ_add2 hS2_h (hS2_pc.trans hL7.symm)
      (by rw [hS2_base, hS2_reg0]; exact two_lt_three_mul (le_of_lt hbase1_lt_D0) (le_of_lt hbase2_lt_D0) hPD0_3)
    set S_3a := step Q M_d S_2
    have hS3a_base : S_3a.reg rBase = out1.reg 0 + out2.reg 0 := by rw [hA2.2.2.1, hS2_base, hS2_reg0]
    have hS3a_P : S_3a.reg rP = P := by rw [hA2.2.2.2.2 rP hP_ne_Base, hS2_P]
    -- Step 3b: rMin := P ^ b = Mb
    have hP3 := hspec_pow3 Q M_d P S_3a (fun j hj => hQ_pow3 j (hlen_pow3.symm ▸ hj))
      hA2.1 (hA2.2.1.trans hL8.symm) hS3a_P hPpos (hMb_eq ▸ one_lt_three_mul hMb_le_D0 hPD0_3)
    set S_3p := (step Q M_d)^[b + 1] S_3a
    -- Step 3c: Clear regs 0 .. R - 1
    have hC3 := hspec_clr3 Q M_d S_3p (fun j hj => hQ_clr3 j (hlen_clr3.symm ▸ hj))
      hP3.1 (hP3.2.1.trans hL9.symm) hMd_pos
    set S_3c := (step Q M_d)^[R] S_3p
    -- Step 3d: Simulate p at offset BASE = out1.reg 0 + out2.reg 0
    let data := n :: (build n w).length :: (build n w).flatMap (fun e => [e.1, e.2])
    let s3_0 : Config := ⟨0, fun _ => 0, fun a => data.getD a 0, false⟩
    set K3 := P ^ (max b (2 * C + 4))
    have hMb_le_K3 : Mb ≤ K3 := by rw [hMb_eq]; exact Nat.pow_le_pow_right hPpos (le_max_left _ _)
    have hK3_pos : 0 < K3 := lt_of_lt_of_le hMb_pos hMb_le_K3
    have hs3_mem_bd : ∀ a, s3_0.mem a < K3 := by
      intro a
      exact lt_of_lt_of_le (data_getD_lt_pow he_bd hE_poly a)
        (Nat.pow_le_pow_right hPpos (le_max_right _ _))
    have hS3c_min : S_3c.reg rMin = Mb := by rw [hC3.2.2.2.2 rMin hMin_ge, hP3.2.2.1, hMb_eq]
    have hS3c_base : S_3c.reg rBase = out1.reg 0 + out2.reg 0 := by
      rw [hC3.2.2.2.2 rBase hBase_ge, hP3.2.2.2.2 rBase hBase_ne_Min, hS3a_base]
    have hS3c_mem : ∀ a, S_3c.mem ((out1.reg 0 + out2.reg 0) + a) = s3_0.mem a := by
      intro a
      rw [hC3.2.2.2.1, hP3.2.2.2.1, hA2.2.2.2.1, Nat.add_assoc, hS2_mem (out2.reg 0 + a)]
      exact hu2_mem a
    obtain ⟨δ3, hδ3_le, hS3_h, hS3_pc, hS3_reg, _, _⟩ :=
      hspec_sim3 Q Mb M_d (out1.reg 0 + out2.reg 0) K3 hQ_sim3 hMb_pos hdvdb hMb_le_K3
        (three_lt_three_mul hbase1_lt_D0 hbase2_lt_D0 hK3_le_D0 hPD0_3)
        (two_lt_three_mul hK3_le_D0 hMb_le_D0 hPD0_3)
        s3_0 t S_3c rfl (fun _ => hK3_pos) hs3_mem_bd hout_halted
        hC3.1 (by rw [hC3.2.1, ← hL10]; simp [s3_0]) hS3c_min hS3c_base hC3.2.2.1 hS3c_mem
    set S_3 := (step Q M_d)^[δ3] S_3c
    -- Step 4: Execute final halt instruction
    let u_tot := δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1) + R + δ3 + 1
    have hrun_eq : run Q d n w u_tot = step Q M_d S_3 := by
      unfold run
      dsimp only
      change (step Q M_d)^[u_tot] S0 = step Q M_d S_3
      have h1 : (step Q M_d)^[δ_boot + (d1 + 1)] S0 = S_1p := by rw [step_iterate_add]
      have h2 : (step Q M_d)^[δ_boot + (d1 + 1) + R] S0 = S_1c := by rw [step_iterate_add, h1]
      have h3 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1] S0 = S_1 := by rw [step_iterate_add, h2]
      have h4 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1] S0 = S_2a := by
        rw [step_iterate_add, h3, Function.iterate_one]
      have h5 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1)] S0 = S_2p := by
        rw [step_iterate_add, h4]
      have h6 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R] S0 = S_2c := by
        rw [step_iterate_add, h5]
      have h7 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2] S0 = S_2 := by
        rw [step_iterate_add, h6]
      have h8 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1] S0 = S_3a := by
        rw [step_iterate_add, h7, Function.iterate_one]
      have h9 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1)] S0 = S_3p := by
        rw [step_iterate_add, h8]
      have h10 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1) + R] S0 = S_3c := by
        rw [step_iterate_add, h9]
      have h11 : (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1) + R + δ3] S0 = S_3 := by
        rw [step_iterate_add, h10]
      change (step Q M_d)^[δ_boot + (d1 + 1) + R + δ1 + 1 + (d2 + 1) + R + δ2 + 1 + (b + 1) + R + δ3 + 1] S0 = _
      rw [step_iterate_add, h11, Function.iterate_one]
    have hfinal_step : step Q M_d S_3 = { S_3 with halted := true } := by
      unfold step
      have hpc_eq : S_3.pc = L11.length := by rw [hS3_pc, hL11]
      simp [hS3_h, hpc_eq, hQ_halt]
    refine ⟨u_tot, ?_, ?_, ?_⟩
    · obtain ⟨hK11, hu_eq⟩ := u_tot_le_kconst δ_boot d1 d2 b R δ1 δ2 δ3
      exact time_bound_combine hK11 hu_eq hδ_boot_le hδ1_le hδ2_le hδ3_le hu1_bd hu2_bd
    · rw [hrun_eq, hfinal_step]
    · rw [hrun_eq, hfinal_step]
      exact hS3_reg 0 hR_pos

end OMA.R_mo_104415_R1_H2_R1
