import OMAStatements.S_mo_248192
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_248192
open scoped BigOperators

private theorem node_nonempty {c : ℕ} (x : Node c) : x.val.Nonempty :=
  Finset.card_pos.mp (by simp [x.property])

private theorem rainbow_upper {c : ℕ} (G : SimpleGraph (Node c)) (hG : Rainbow G) :
    G.edgeSet.ncard ≤ c ^ 3 := by
  classical
  have hdegree (v : Node c) : G.degree v ≤ c := by
    rw [← G.card_neighborSet_eq_degree]
    let f (x : G.neighborSet v) : Fin c := x.val.val.min' (node_nonempty x.val)
    have hf : Function.Injective f := by
      intro x y h
      by_contra hne
      have hd := hG v x.val y.val x.property y.property (fun he => hne (Subtype.ext he))
      have hx : f x ∈ x.val.val := Finset.min'_mem _ _
      have hy : f y ∈ y.val.val := Finset.min'_mem _ _
      rw [h] at hx
      exact (Finset.disjoint_left.mp hd) hx hy
    simpa using Fintype.card_le_of_injective f hf
  have hcard : Fintype.card (Node c) ≤ c ^ 2 := by
    simpa [Fintype.card_finset_len] using Nat.choose_le_pow c 2
  have hsum : (∑ v : Node c, G.degree v) ≤ c ^ 2 * c := by
    calc
      (∑ v : Node c, G.degree v) ≤ ∑ _v : Node c, c :=
        Finset.sum_le_sum fun v _ => hdegree v
      _ ≤ c ^ 2 * c := by simpa using Nat.mul_le_mul_right c hcard
  rw [G.sum_degrees_eq_twice_card_edges, ← G.card_edgeSet, Set.fintypeCard_eq_ncard,
    ← pow_succ] at hsum
  norm_num only [Nat.reduceAdd] at hsum
  omega

private def nodeSum {c : ℕ} (x : Node c) : ℕ := ∑ j ∈ x.val, j.val

private theorem eq_of_sum_eq_of_mem {c : ℕ} {x y : Node c} {a : Fin c}
    (hx : a ∈ x.val) (hy : a ∈ y.val) (h : nodeSum x = nodeSum y) : x = y := by
  have pair (v : Node c) (hv : a ∈ v.val) :
      ∃ b : Fin c, b ≠ a ∧ v.val = {a, b} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
      (show (v.val.erase a).card = 1 by rw [Finset.card_erase_of_mem hv, v.property])
    have hb' : b ∈ v.val.erase a := by simp [hb]
    exact ⟨b, (Finset.mem_erase.mp hb').1, by rw [← Finset.insert_erase hv, hb]⟩
  obtain ⟨b, hb, hxb⟩ := pair x hx
  obtain ⟨d, hd, hyd⟩ := pair y hy
  have hbd : b = d := by
    apply Fin.ext
    simpa [nodeSum, hxb, hyd, hb.symm, hd.symm] using h
  subst d
  exact Subtype.ext (hxb.trans hyd.symm)

private def sumGraph (c : ℕ) : SimpleGraph (Node c) where
  Adj x y := x ≠ y ∧ nodeSum x = nodeSum y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem rainbow_sumGraph (c : ℕ) : Rainbow (sumGraph c) := by
  intro v x y hx hy hne
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    hne (eq_of_sum_eq_of_mem ha hb (hx.2.symm.trans hy.2))

private def pairNode {c : ℕ} (a b : Fin c) (h : a < b) : Node c :=
  ⟨{a, b}, by simp [ne_of_lt h]⟩

private theorem pairNode_sum {c : ℕ} {a b : Fin c} (h : a < b) :
    nodeSum (pairNode a b h) = a.val + b.val := by
  simp [nodeSum, pairNode, ne_of_lt h]

private theorem pairNode_eq {c : ℕ} {a b a' b' : Fin c} {h : a < b} {h' : a' < b'}
    (he : pairNode a b h = pairNode a' b' h') : a = a' ∧ b = b' := by
  have hmin (j k : Fin c) (hjk : j < k) :
      (pairNode j k hjk).val.min' (node_nonempty (pairNode j k hjk)) = j := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp [pairNode])
    · apply Finset.le_min'
      intro z hz
      simp [pairNode] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact hjk.le
  have ha : a = a' := by
    simpa only [hmin] using congrArg (fun x => x.val.min' (node_nonempty x)) he
  have hs := congrArg nodeSum he
  rw [pairNode_sum, pairNode_sum, ha] at hs
  exact ⟨ha, Fin.ext (Nat.add_left_cancel hs)⟩

private theorem sumGraph_lower {c m : ℕ} (hm : 5 * m ≤ c) :
    m ^ 3 ≤ (sumGraph c).edgeSet.ncard := by
  classical
  let left (x y : Fin m) : Node c :=
    pairNode ⟨x, by omega⟩ ⟨4 * m + y, by omega⟩ (by
      change x.val < 4 * m + y.val
      omega)
  let right (x y z : Fin m) : Node c :=
    pairNode ⟨m + z, by omega⟩ ⟨3 * m + x + y - z, by omega⟩ (by
      change m + z.val < 3 * m + x.val + y.val - z.val
      omega)
  have hne (x y x' y' z' : Fin m) : left x y ≠ right x' y' z' := by
    intro h
    have hmin := congrArg Fin.val (pairNode_eq h).1
    change x.val = m + z'.val at hmin
    omega
  let f (p : Fin m × Fin m × Fin m) : (sumGraph c).edgeSet :=
    ⟨s(left p.1 p.2.1, right p.1 p.2.1 p.2.2), by
      rw [SimpleGraph.mem_edgeSet]
      refine ⟨hne _ _ _ _ _, ?_⟩
      dsimp only [left, right]
      rw [pairNode_sum, pairNode_sum]
      change p.1.val + (4 * m + p.2.1.val) =
        m + p.2.2.val + (3 * m + p.1.val + p.2.1.val - p.2.2.val)
      have hz := p.2.2.isLt
      omega⟩
  have hf : Function.Injective f := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ he
    have he' := congrArg (fun e : (sumGraph c).edgeSet => e.val) he
    change s(left x y, right x y z) = s(left x' y', right x' y' z') at he'
    rcases Sym2.eq_iff.mp he' with ⟨hl, hr⟩ | ⟨hl, _⟩
    · have hl' := pairNode_eq hl
      have hr' := pairNode_eq hr
      have hx := congrArg Fin.val hl'.1
      have hy := congrArg Fin.val hl'.2
      have hz := congrArg Fin.val hr'.1
      change x.val = x'.val at hx
      change 4 * m + y.val = 4 * m + y'.val at hy
      change m + z.val = m + z'.val at hz
      have hy' : y = y' := Fin.ext (Nat.add_left_cancel hy)
      have hz' : z = z' := Fin.ext (Nat.add_left_cancel hz)
      exact Prod.ext (Fin.ext hx) (Prod.ext hy' hz')
    · exact (hne _ _ _ _ _ hl).elim
  have hcard := Fintype.card_le_of_injective f hf
  rw [Set.fintypeCard_eq_ncard] at hcard
  simpa [pow_succ, Nat.mul_assoc] using hcard

theorem OMA.solution : type_of% @OMA.S_mo_248192.main := by
  refine ⟨1 / 1000, 1, by norm_num, by norm_num, 5, ?_⟩
  intro c hc
  constructor
  · intro G hG
    simpa using (show (G.edgeSet.ncard : ℝ) ≤ ((c ^ 3 : ℕ) : ℝ) by
      exact_mod_cast rainbow_upper G hG)
  · refine ⟨sumGraph c, rainbow_sumGraph c, ?_⟩
    let m := c / 5
    have hm : 5 * m ≤ c := by dsimp [m]; omega
    have hcm : c ≤ 10 * m := by dsimp [m]; omega
    have hcr : (c : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast hcm
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg c : 0 ≤ (c : ℝ)) hcr 3
    rw [mul_pow] at hpow
    norm_num at hpow
    have hl : (m : ℝ) ^ 3 ≤ ((sumGraph c).edgeSet.ncard : ℝ) := by
      exact_mod_cast sumGraph_lower hm
    calc
      1 / 1000 * (c : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by linarith only [hpow]
      _ ≤ ((sumGraph c).edgeSet.ncard : ℝ) := hl
