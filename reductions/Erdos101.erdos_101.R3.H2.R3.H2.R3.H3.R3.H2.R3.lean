import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3

/-!
# Logarithmic sets of centers on four-point lines

For any fixed positive density of pairs on four-point lines, there is a
constant M₀ such that all fixed scales M ≥ M₀ admit a positive-power
extraction with floor(log₂(n)/M) centers. The geometric hypothesis asks
for sparsity at arbitrarily large fixed M. Its threshold may depend on M.
-/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3
open EuclideanGeometry Finset
open scoped Classical

/-- A positive density of marked pairs, on four-point lines, yields more
than an inverse tenth-power fraction of growing root sets. Each supports
more than the nineteen-tenths power of the point count in marked pairs. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → ∀ E ⊆ T.powersetCard 2,
    (∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) →
    T.card^2 ≤ s*E.card →
    ∀ r : ℕ, 1 ≤ r → 2^(M*r) ≤ T.card → T.card < 2^(M*(r+1)) →
    ∃ A ⊆ T.powersetCard r, (T.card.choose r)^10 < T.card*A.card^10 ∧
      ∀ R ∈ A, ∃ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
        ∃ F ⊆ X.powersetCard 2, T.card^19 < F.card^10 ∧
          ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
            ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)

/-- Outside a proportion at most the inverse tenth power of the point
count, growing root sets support fewer than its nineteen-tenths power in
marked pairs. The marks may be chosen after seeing the roots. -/
def H2 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ M : ℕ, L ≤ M ∧ ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ r : ℕ, 1 ≤ r → 2^(M*r) ≤ T.card → T.card < 2^(M*(r+1)) →
    ∃ Bad ⊆ T.powersetCard r, T.card*Bad.card^10 ≤ (T.card.choose r)^10 ∧
      ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) →
        ∀ F ⊆ X.powersetCard 2,
          (∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
            ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
          F.card^10 < T.card^19

lemma interval_for {M n : ℕ} (hM : 0 < M) (hn : 2^M ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ 2^(M*r) ≤ n ∧ n < 2^(M*(r+1)) := by
  let b := 2^M
  have hb : 1 < b := one_lt_pow₀ (by decide) (by omega)
  let r := Nat.log b n
  have hn0 : n ≠ 0 := by change b ≤ n at hn; omega
  have hlo : b^r ≤ n := Nat.pow_log_le_self b hn0
  have hhi : n < b^(r+1) := Nat.lt_pow_succ_log_self hb n
  have hr : 1 ≤ r := by
    by_contra! h
    have hr0 : r=0 := by omega
    simp only [hr0,zero_add,pow_one] at hhi
    exact hhi.not_ge hn
  exact ⟨r,hr,by simpa [b,pow_mul] using hlo,by simpa [b,pow_mul] using hhi⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H2 := by
  intro extract sparse
  refine ⟨5,le_rfl,?_⟩
  intro b hb
  obtain ⟨M₀,hM₀,hd⟩ := extract b hb
  obtain ⟨M,hle,S,hS⟩ := sparse M₀ hM₀
  obtain ⟨N,hN⟩ := hd M hle
  refine ⟨max (2^M) (max N S),?_⟩
  intro T hn hcap
  have hpow : 2^M ≤ T.card := (le_max_left ..).trans hn
  have hnpos : 0 < T.card := (pow_pos (by decide : 0 < 2) M).trans_le hpow
  obtain ⟨r,hr,hlo,hhi⟩ := interval_for (show 0 < M by omega) hpow
  obtain ⟨Bad,_hBad,hsmall,hgood⟩ := hS T (by omega) hcap r hr hlo hhi
  refine ⟨∅,by simpa using pow_pos (show 0 < T.card by omega) 5,?_⟩
  intro R _ _ X hX _ F hF hqual
  by_contra! hlarge
  have hFT : F ⊆ T.powersetCard 2 := by
    intro e he
    obtain ⟨hex,hcard⟩ := mem_powersetCard.mp (hF he)
    exact mem_powersetCard.mpr ⟨hex.trans (hX.trans sdiff_subset),hcard⟩
  obtain ⟨A,hA,hcount,hfamily⟩ := hN T (by omega) hcap F hFT
    (fun e he => (hqual e he).2.1) hlarge r hr hlo hhi
  have hlt : Bad.card < A.card := by
    by_contra! hx
    exact (Nat.not_lt_of_ge
      ((Nat.mul_le_mul_left T.card (Nat.pow_le_pow_left hx 10)).trans hsmall)) hcount
  obtain ⟨Q,hQA,hQB⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨Y,hY,hdir,G,hG,hbig,hgeom⟩ := hfamily Q hQA
  exact (Nat.not_lt_of_ge hbig.le) (hgood Q (hA hQA) hQB Y hY hdir G hG hgeom)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3
