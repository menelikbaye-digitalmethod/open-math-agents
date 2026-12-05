import OMAStatements.S_arxiv_2610_32789
import Mathlib

/-!
# Reduction of arxiv-2610.32789: bipartite fiber lower bound for (q=2, h=1) and O-split

Proves `2^n ≤ n * T 2 n 2` for all `n ≥ 1` (hence `(2^n / n) =O[atTop] T 2 n 2`) by
partitioning `Fin n → Fin 2` into `n` fibers `∑ i, (x i).1 * i.1 ≡ c (mod n)` and
showing each fiber induces a bipartite (hence triangle-free) subgraph of `hammingGraph 2 n 2`,
then splits `OMA.S_arxiv_2610_32789.main` into the `=O` upper bound (`H1`) and the
remaining `(q, h) ≠ (2, 1)` `=O` lower bound (`H2`).
-/

namespace OMA.R_arxiv_2610_32789_R1

open OMA.S_arxiv_2610_32789 Asymptotics Filter

private lemma T_ge_of_cliqueFree {q n r : ℕ} (A : Finset (Fin n → Fin q))
    (hA : ((hammingGraph q n r).induce (A : Set (Fin n → Fin q))).CliqueFree 3) :
    A.card ≤ T q n r := by
  apply le_csSup
  · refine ⟨q ^ n, ?_⟩
    rintro k ⟨B, rfl, _⟩
    calc B.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ B
      _ = q ^ n := by simp
  · exact ⟨A, rfl, hA⟩

private lemma hammingDist_two_cases {n : ℕ} {x y : Fin n → Fin 2}
    (hxy : hammingDist x y = 2) :
    ∃ i j : Fin n, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j ∧
      ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k := by
  let D := Finset.univ.filter (fun k : Fin n => x k ≠ y k)
  have hD : D.card = 2 := by simpa [D, hammingDist] using hxy
  obtain ⟨i, j, hij, hDij⟩ := Finset.card_eq_two.mp hD
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · have hi : i ∈ D := by rw [hDij]; simp
    exact (Finset.mem_filter.mp hi).2
  · have hj : j ∈ D := by rw [hDij]; simp
    exact (Finset.mem_filter.mp hj).2
  · intro k hki hkj
    by_contra hne
    have hk : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    rw [hDij] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> contradiction

private lemma weight_diff_of_hammingDist_two {n : ℕ} {x y : Fin n → Fin 2}
    (hxy : hammingDist x y = 2) :
    let wx := ∑ k : Fin n, (x k).1
    let wy := ∑ k : Fin n, (y k).1
    let sx := ∑ k : Fin n, (x k).1 * k.1
    let sy := ∑ k : Fin n, (y k).1 * k.1
    (wx = wy ∧ sx % n ≠ sy % n) ∨ (wx + 2 = wy ∨ wy + 2 = wx) := by
  obtain ⟨i, j, hij, hxi, hxj, hrest⟩ := hammingDist_two_cases hxy
  have h01 : ∀ z : Fin 2, z.1 = 0 ∨ z.1 = 1 := fun z => by omega
  have hneq : ∀ a b : Fin 2, a ≠ b → (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) := by
    intro a b hab
    rcases h01 a with ha | ha <;> rcases h01 b with hb | hb
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
  have hsum_w : ∀ f : Fin n → ℕ,
      ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    ring
  have hrest_w : ∑ k ∈ (Finset.univ.erase i).erase j, (x k).1 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (y k).1 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hrest k hki hkj]
  have hrest_s : ∑ k ∈ (Finset.univ.erase i).erase j, (x k).1 * k.1 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (y k).1 * k.1 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hrest k hki hkj]
  dsimp only
  rw [hsum_w (fun k => (x k).1), hsum_w (fun k => (y k).1), hrest_w,
      hsum_w (fun k => (x k).1 * k.1), hsum_w (fun k => (y k).1 * k.1), hrest_s]
  have hi_lt : i.1 < n := i.isLt
  have hj_lt : j.1 < n := j.isLt
  have hij_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases hneq (x i) (y i) hxi with ⟨hxi0, hyi1⟩ | ⟨hxi1, hyi0⟩ <;>
    rcases hneq (x j) (y j) hxj with ⟨hxj0, hyj1⟩ | ⟨hxj1, hyj0⟩
  · right; left; omega
  · left
    refine ⟨by omega, ?_⟩
    rw [hxi0, hyi1, hxj1, hyj0]
    intro hmod
    simp only [zero_mul, one_mul, zero_add, add_zero] at hmod
    have hme : j.1 ≡ i.1 [MOD n] := Nat.ModEq.add_right_cancel' _ hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi_lt] at hme
    exact hij_nat hme.symm
  · left
    refine ⟨by omega, ?_⟩
    rw [hxi1, hyi0, hxj0, hyj1]
    intro hmod
    simp only [zero_mul, one_mul, zero_add, add_zero] at hmod
    have hme : i.1 ≡ j.1 [MOD n] := Nat.ModEq.add_right_cancel' _ hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hme
    exact hij_nat hme
  · right; right; omega

private lemma fiber_cliqueFree {n : ℕ} (c : ℕ) :
    let A : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun x => (∑ k : Fin n, (x k).1 * k.1) % n = c)
    ((hammingGraph 2 n 2).induce (A : Set (Fin n → Fin 2))).CliqueFree 3 := by
  intro A S hS
  have hS3 : S.card = 3 := hS.card_eq
  obtain ⟨a, b, d, hab, had, hbd, hS_eq⟩ := Finset.card_eq_three.mp hS3
  have haA : (∑ k : Fin n, (a.1 k).1 * k.1) % n = c := (Finset.mem_filter.mp a.2).2
  have hbA : (∑ k : Fin n, (b.1 k).1 * k.1) % n = c := (Finset.mem_filter.mp b.2).2
  have hdA : (∑ k : Fin n, (d.1 k).1 * k.1) % n = c := (Finset.mem_filter.mp d.2).2
  have hab_adj : (hammingGraph 2 n 2).Adj a.1 b.1 :=
    hS.isClique (by rw [hS_eq]; simp) (by rw [hS_eq]; simp) hab
  have had_adj : (hammingGraph 2 n 2).Adj a.1 d.1 :=
    hS.isClique (by rw [hS_eq]; simp) (by rw [hS_eq]; simp) had
  have hbd_adj : (hammingGraph 2 n 2).Adj b.1 d.1 :=
    hS.isClique (by rw [hS_eq]; simp) (by rw [hS_eq]; simp) hbd
  have hdist : ∀ u v : Fin n → Fin 2, (hammingGraph 2 n 2).Adj u v → hammingDist u v = 2 := by
    intro u v huv
    rcases huv.2 with h | h
    · exact h
    · rw [hammingDist_comm]; exact h
  have hab_d := weight_diff_of_hammingDist_two (hdist a.1 b.1 hab_adj)
  have had_d := weight_diff_of_hammingDist_two (hdist a.1 d.1 had_adj)
  have hbd_d := weight_diff_of_hammingDist_two (hdist b.1 d.1 hbd_adj)
  rcases hab_d with ⟨_, hne⟩ | hab_w
  · exact hne (haA.trans hbA.symm)
  rcases had_d with ⟨_, hne⟩ | had_w
  · exact hne (haA.trans hdA.symm)
  rcases hbd_d with ⟨_, hne⟩ | hbd_w
  · exact hne (hbA.trans hdA.symm)
  omega

private lemma T_2_n_2_lower (n : ℕ) (hn : 1 ≤ n) : 2 ^ n ≤ n * T 2 n 2 := by
  let f : (Fin n → Fin 2) → ℕ := fun x => (∑ k : Fin n, (x k).1 * k.1) % n
  have hrange : ∀ x ∈ (Finset.univ : Finset (Fin n → Fin 2)), f x ∈ Finset.range n := by
    intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hpart : (2 ^ n : ℕ) = ∑ c ∈ Finset.range n,
      (Finset.univ.filter fun x : Fin n → Fin 2 => f x = c).card := by
    have hcard : (Finset.univ : Finset (Fin n → Fin 2)).card = 2 ^ n := by simp
    rw [← hcard]
    exact Finset.card_eq_sum_card_fiberwise hrange
  rw [hpart]
  calc ∑ c ∈ Finset.range n, (Finset.univ.filter fun x : Fin n → Fin 2 => f x = c).card
      ≤ ∑ _c ∈ Finset.range n, T 2 n 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact T_ge_of_cliqueFree _ (fiber_cliqueFree c)
    _ = n * T 2 n 2 := by simp [Finset.sum_const, smul_eq_mul]

private lemma lower_q2_h1 :
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ 1) =O[atTop] (fun n : ℕ => (T 2 n (2 * 1) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hpos : (0 : ℝ) < n := by positivity
  have hle : (2 : ℝ) ^ n ≤ (n : ℝ) * (T 2 n 2 : ℝ) := by
    exact_mod_cast T_2_n_2_lower n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
      one_mul, pow_one, mul_one]
  exact (div_le_iff₀ hpos).mpr (by linarith)

def H1 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ h : ℕ, 1 ≤ h →
    (fun n : ℕ => (T q n (2 * h) : ℝ)) =O[atTop] (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h)

def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ h : ℕ, 1 ≤ h → ¬ (q = 2 ∧ h = 1) →
    (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop] (fun n : ℕ => (T q n (2 * h) : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_32789.main := by
  intro h1 h2 q hq h hh
  refine ⟨h1 q hq h hh, ?_⟩
  by_cases h21 : q = 2 ∧ h = 1
  · rcases h21 with ⟨rfl, rfl⟩
    exact lower_q2_h1
  · exact h2 q hq h hh h21

end OMA.R_arxiv_2610_32789_R1
