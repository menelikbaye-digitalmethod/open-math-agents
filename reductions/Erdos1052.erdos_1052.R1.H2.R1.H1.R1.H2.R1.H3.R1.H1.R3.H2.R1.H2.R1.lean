import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1

-- Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.H2.R1.H2
-- Credit: @AmfixXx (Granica)
-- Separate the pure binary leaves from the height of the prime-divisor forest.
-- The checked ancestor facts give unique parent and closure, and the five ledger
-- bounds all other leaves. Three explicit obstructions remove exponent classes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_child one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1
  (five_supplier_count)

-- A forest with at most L bottom vertices and at most D levels has at most L*D vertices.
private theorem card_by_depth (U : Finset ℕ) (g depth : ℕ → ℕ)
    (step : ∀ p ∈ U, g p ∈ U → depth (g p) < depth p)
    (unique : ∀ p ∈ U, ∀ q ∈ U, g p ∈ U → g p = g q → p = q)
    (D : ℕ) (bound : ∀ p ∈ U, depth p < D) :
    U.card ≤ D * (U.filter (fun p => g p ∉ U)).card := by
  classical
  let L := U.filter (fun p => g p ∉ U)
  let F : ℕ → Finset ℕ := fun k => U.filter (fun p => depth p < k)
  have cap : ∀ k : ℕ, (F k).card ≤ k * L.card := by
    intro k
    induction k with
    | zero => simp [F]
    | succ k ih =>
      let X := (F (k + 1)).filter (fun p => g p ∈ U)
      let Y := (F (k + 1)).filter (fun p => g p ∉ U)
      have subY : Y ⊆ L := by
        intro p hp
        obtain ⟨hpF, hn⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpF).1, hn⟩
      have maps : X.image g ⊆ F k := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hpF, hgp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpU, hdepth⟩ := Finset.mem_filter.mp hpF
        exact Finset.mem_filter.mpr ⟨hgp, by have := step p hpU hgp; omega⟩
      have inj : Set.InjOn g (X : Set ℕ) := by
        intro p hp q hq he
        obtain ⟨hpF, hgp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hqF, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        exact unique p (Finset.mem_filter.mp hpF).1 q (Finset.mem_filter.mp hqF).1 hgp he
      have hx : X.card ≤ (F k).card := by
        have hc := Finset.card_le_card maps
        rw [Finset.card_image_of_injOn inj] at hc
        exact hc
      have hy : Y.card ≤ L.card := Finset.card_le_card subY
      have hsum : X.card + Y.card = (F (k+1)).card := by
        exact Finset.card_filter_add_card_filter_not (s := F (k+1)) (fun p => g p ∈ U)
      rw [Nat.succ_mul]
      omega
  have hFD : F D = U := by
    ext p
    simp only [F, Finset.mem_filter]
    exact ⟨And.left, fun hp => ⟨hp, bound p hp⟩⟩
  have hc := cap D
  rw [hFD] at hc
  exact hc

-- Closure and unique-source certificates for three excluded exponent classes.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem forbidden_classes {a j h : ℕ} {U : Finset ℕ}
    (primes : ∀ p ∈ U, p.Prime ∧ p % 3 = 1)
    (balance : (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) =
      2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p)) :
    a % 36 ≠ 18 ∧ a % 348 ≠ 174 ∧ a % 1516 ≠ 758 := by
  have hp : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hpu =>
    ⟨(primes p hpu).1, by intro he; have hr := (primes p hpu).2; omega⟩
  obtain ⟨child, seed, uniq, _, _, _, _, _⟩ :=
    facts (N := ({5} : Finset ℕ)) hp (prime_dvd_prime_pow (z := 5) (e := h) (by decide)) balance
  have lift {e0 : ℕ} (hm : a % (2 * e0) = e0) :
      1 + 2 ^ e0 ∣ 2 ^ a + 1 := by
    simpa only [add_comm 1] using
      (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := e0) (e := a) hm)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have h109 : 109 ∈ U := seed 109 (by decide) (by decide) (by decide)
      ((by decide : 109 ∣ 1 + 2 ^ 18).trans (lift (e0 := 18) hm))
    have h11 : 11 ∈ U := child 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
    have hbad := (primes 11 h11).2
    norm_num at hbad
  · intro hm
    have h29581 : 29581 ∈ U := seed 29581 (by norm_num) (by decide) (by decide)
      ((by exact ⟨809480505257750360428963601609938169569750812485, by norm_num⟩ : 29581 ∣ 1 + 2 ^ 174).trans (lift (e0 := 174) hm))
    have h2113 : 2113 ∈ U := child 2113 (by decide) (by decide) (by decide) 29581 h29581 (by decide)
    have he := uniq 7 (by decide) (by decide) (by decide) 29581 h29581 2113 h2113 (by decide) (by decide)
    norm_num at he
  · intro hm
    have h4549 : 4549 ∈ U := seed 4549 (by norm_num) (by decide) (by decide)
      ((by exact ⟨333288843594726548578022704265039052894713728531660592287421522507103843368386442747306758874857128187189090901058928045263120166373021197877514133223214652946658729945122276519879301604662091948707605550695480108714837493005, by
        rw [show (758 : ℕ) = 6 * 126 + 2 by decide, pow_add, pow_mul]
        norm_num⟩ : 4549 ∣ 1 + 2 ^ 758).trans (lift (e0 := 758) hm))
    have h13 : 13 ∈ U := child 13 (by decide) (by decide) (by decide) 4549 h4549 (by decide)
    have he := uniq 7 (by decide) (by decide) (by decide) 4549 h4549 13 h13 (by decide) (by decide)
    norm_num at he

-- Bound the number of bottom vertices that have no factor of five in the successor.
-- By closure these are exactly the binary leaves (Mersenne primes).
def H1 : Prop :=
  ∀ H : ℕ, ∃ L : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    (U.filter (fun p => ¬ 5 ∣ p + 1 ∧ ∀ q ∈ U, ¬ q ∣ p + 1)).card ≤ L

-- Bound the height by finding a uniform finite rank on the descending divisibility edges.
def H2 : Prop :=
  ∀ H : ℕ, ∃ D : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    ∃ depth : ℕ → ℕ, (∀ p ∈ U, depth p < D) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∣ p + 1 → depth q < depth p)

-- Combining width and height is elementary; the main proof discharges the forest bookkeeping.
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1.H2 := by
  classical
  intro width height H
  obtain ⟨L, hL⟩ := width H
  obtain ⟨D, hD⟩ := height H
  refine ⟨D * (L + H), ?_⟩
  intro a j h U seven hh primes mod4 no5 balance lower upper spent
  obtain ⟨n9, n87, n379⟩ := forbidden_classes primes balance
  have hW := hL a j h U seven hh primes mod4 no5 balance lower upper spent n9 n87 n379
  obtain ⟨depth, hbound, hstep⟩ := hD a j h U seven hh primes mod4 no5 balance lower upper spent n9 n87 n379
  have hP : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(primes p hp).1, by intro he; have hr := (primes p hp).2; omega⟩
  obtain ⟨child, _, uniq, _, _, _, _, _⟩ :=
    facts (N := ({5} : Finset ℕ)) hP (prime_dvd_prime_pow (z := 5) (e := h) (by decide)) balance
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have gmem : ∀ p ∈ U, g p ≠ 1 → g p ∈ U := by
    intro p hp hne
    obtain ⟨gprime, gtwo, gfive⟩ := (hg p).2.2.1 hne
    exact child (g p) gprime gtwo gfive p hp (hg p).1
  have hnot1 : ∀ p ∈ U, g p ∈ U → g p ≠ 1 := by
    intro p hp hgp he
    exact Nat.not_prime_one (he ▸ (primes (g p) hgp).1)
  have hinj : ∀ p ∈ U, ∀ q ∈ U, g p ∈ U → g p = g q → p = q := by
    intro p hp q hq hgp he
    obtain ⟨gp, gt, gf⟩ := (hg p).2.2.1 (hnot1 p hp hgp)
    exact uniq (g p) gp gt gf p hp q hq (hg p).1 (he.symm ▸ (hg q).1)
  let B := U.filter (fun p => g p ∉ U)
  let M := U.filter (fun p => ¬ 5 ∣ p + 1 ∧ ∀ q ∈ U, ¬ q ∣ p + 1)
  let V := U.filter (fun p => 5 ∣ p + 1)
  have hV : V.card ≤ H := by
    have hc := five_supplier_count primes mod4 balance
    dsimp [V]
    omega
  have hsub : B ⊆ M ∪ V := by
    intro p hp
    obtain ⟨hpU, hgn⟩ := Finset.mem_filter.mp hp
    by_cases h5 : 5 ∣ p + 1
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpU, h5⟩))
    · have h1 : g p = 1 := by
        by_contra hn
        exact hgn (gmem p hpU hn)
      have leaf : ∀ q ∈ U, ¬ q ∣ p + 1 := by
        intro q hq hd
        have hq5 := (hg p).2.1 h1 q (hP q hq).1 (hP q hq).2 hd
        have qeq : q = 5 := Finset.mem_singleton.mp hq5
        exact h5 (qeq ▸ hd)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpU, h5, leaf⟩))
  have hB : B.card ≤ L + H := by
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le M V
    change M.card ≤ L at hW
    omega
  have htotal := card_by_depth U g depth
    (fun p hp hgp => hstep p hp (g p) hgp (hg p).1) hinj D hbound
  change U.card ≤ D * B.card at htotal
  exact (Finset.card_filter_le U (fun p => ¬ 5 ∣ p + 1)).trans
    (htotal.trans (Nat.mul_le_mul_left D hB))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1
